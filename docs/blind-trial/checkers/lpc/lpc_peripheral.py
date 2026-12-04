"""Independent LPC peripheral (target) model and protocol checker.

Written from the Intel Low Pin Count Interface Specification 1.1 (document 251289-001) and the
implementer's INTERFACE.md (pin map and declared subset) only.

The model works at the pad level, one call per chip cycle (20 ns at 50 MHz). It does not
depend on cocotb: the cocotb test and the pure-Python self-test both drive it the same way:

    uio_in = model.uio_in()              # pad levels the chip sees on this step
    uio_out, uio_oe = <chip step>(uio_in)
    model.observe(uio_out, uio_oe)       # one chip cycle; checks and target reactions

Pads (INTERFACE.md): uio[3:0] LAD (pull-up), uio[4] LCLK (pull-down), uio[5] LFRAME#
(pull-up), uio[6] LRESET# (pull-up), uio[7] unused (no pull, read as 0).

Every rule broken is recorded in `violations` as (chip cycle, LPC clock number, text). Rules
come in two classes, tagged in the text:
  [spec ...]  a rule of the LPC 1.1 / PCI 2.3 specification, always checked;
  [iface]     a property INTERFACE.md declares for this host (its subset and its timing),
              checked when `strict_interface` is true.
"""
from __future__ import annotations

import random
from dataclasses import dataclass, field
from typing import Callable, Dict, List, Optional, Tuple

LAD_MASK = 0x0F
LCLK = 1 << 4
LFRAME = 1 << 5
LRESET = 1 << 6
PULL_UP = LAD_MASK | LFRAME | LRESET  # LCLK pulled down, uio[7] floats (read 0)

SYNC_READY = 0b0000
SYNC_SHORT = 0b0101
SYNC_LONG = 0b0110
SYNC_READY_MORE = 0b1001
SYNC_ERROR = 0b1010
DEFINED_SYNC = (SYNC_READY, SYNC_SHORT, SYNC_LONG, SYNC_ERROR)  # 1001 is DMA only (4.2.1.8)

CYCTYPE_NAMES = {0b00: "io", 0b01: "mem", 0b10: "dma", 0b11: "reserved"}


@dataclass
class Plan:
    """How the target answers one cycle that decodes to it.

    waits: number of wait SYNC clocks before the final SYNC.
    wait_code: SYNC_SHORT or SYNC_LONG (one type per cycle, 4.2.1.8).
    final: SYNC_READY or SYNC_ERROR.
    respond: False = never drive LAD (no device at this address; host must time out).
    reserved: a reserved SYNC nibble to drive (after `waits` waits) until the host aborts.
    delay: chip cycles after the LCLK rising edge at which the target's next nibble appears
      on the pads (1 = the next cycle; INTERFACE.md allows up to 5).
    """
    waits: int = 0
    wait_code: int = SYNC_SHORT
    final: int = SYNC_READY
    respond: bool = True
    reserved: Optional[int] = None
    delay: int = 1


@dataclass
class Txn:
    """One cycle as the peripheral decoded it from the wire."""
    kind: str                 # "io" or "mem"
    write: bool
    addr: int
    data: Optional[int]       # write: byte received; read: byte driven
    result: str = "open"      # "ready", "error", "abort"
    sync_clocks: List[int] = field(default_factory=list)
    start_cycle: int = 0
    end_cycle: int = 0


class LpcPeripheral:
    def __init__(self, *, strict_interface: bool = True, seed: int = 1,
                 default_byte: Optional[Callable[[str, int], int]] = None,
                 setup_spec: int = 1, setup_iface: int = 2):
        self.strict = strict_interface
        self.rng = random.Random(seed)
        self.default_byte = default_byte or (lambda kind, a: (a * 37 + (11 if kind == "io" else 91)) & 0xFF)
        self.io: Dict[int, int] = {}
        self.mem: Dict[int, int] = {}
        self.plans: List[Plan] = []          # consumed one per decoded cycle
        self.default_plan = Plan()
        self.setup_spec = setup_spec
        self.setup_iface = setup_iface

        self.cycle = -1                      # index of the last observed chip cycle
        self.lclk_n = 0                      # LPC clocks (LCLK rising edges) seen
        self.violations: List[Tuple[int, int, str]] = []
        self.log: List[Txn] = []
        self.resets = 0

        # pad history for setup checks: list of (lad, lframe) of the last few cycles
        self._hist: List[Tuple[int, int]] = []
        self._prev_lclk = 0
        self._last_rise = None
        self._high_run = 0
        self._last_out = 0
        self._last_oe = 0

        # target drive: current and scheduled (cycle -> (val, oe))
        self.tgt_val = 0
        self.tgt_oe = 0
        self._sched: Dict[int, Tuple[int, int]] = {}

        self._reset_fsm()

    # ------------------------------------------------------------------ pads
    def _resolve(self, out: int, oe: int) -> int:
        pads = (out & oe) | (PULL_UP & ~oe)
        lad_t = self.tgt_oe & ~oe & LAD_MASK
        pads = (pads & ~lad_t) | (self.tgt_val & lad_t)
        return pads & 0x7F

    def uio_in(self) -> int:
        """Pad levels for the chip's next step: chip outputs of the previous cycle, target
        drive (after any change scheduled for this cycle) and pulls."""
        nxt = self.cycle + 1
        if nxt in self._sched:
            self.tgt_val, self.tgt_oe = self._sched.pop(nxt)
        return self._resolve(self._last_out, self._last_oe)

    def _drive_at(self, cycle: int, val: Optional[int]) -> None:
        self._sched[cycle] = (0, 0) if val is None else (val & 0xF, 0xF)

    # ------------------------------------------------------------------ errors
    def _v(self, msg: str, iface: bool = False) -> None:
        if iface and not self.strict:
            return
        self.violations.append((self.cycle, self.lclk_n, msg))

    # ------------------------------------------------------------------ fsm
    def _reset_fsm(self) -> None:
        self.state = "idle"
        self.frame_run: List[Tuple[int, int]] = []  # (lad, host_oe) of each LFRAME#-low clock
        self.abort_ctx: Optional[str] = None        # why LFRAME# went low mid-cycle
        self.txn: Optional[Txn] = None
        self.nib: List[int] = []
        self.plan: Optional[Plan] = None
        self.tgt_queue: List[Optional[int]] = []     # nibbles to drive on the next rises
        self.undef_sync = 0
        self.undef_consec = 0
        self.wait_kind: Optional[int] = None
        self.read_nibs: List[int] = []

    def observe(self, out: int, oe: int) -> None:
        """One chip cycle: `out`/`oe` are uio_out/uio_oe after the chip's clock edge."""
        self.cycle += 1
        self._last_out, self._last_oe = out, oe
        pads = self._resolve(out, oe)
        if oe & self.tgt_oe & LAD_MASK:
            self._v(f"[spec 4.2.1.4] LAD contention: host drives oe={oe & 0xF:04b} while the "
                    f"target drives LAD (state {self.state})")
        if oe & 0x80:
            self._v("[iface] uio[7] is driven; INTERFACE.md says uio_oe[7] = 0", iface=True)
        lad, lframe, lclk, lreset = pads & 0xF, (pads >> 5) & 1, (pads >> 4) & 1, (pads >> 6) & 1
        self._hist.append((lad, lframe, oe & LAD_MASK))
        if len(self._hist) > 4:
            self._hist.pop(0)

        if not lreset:
            if self.state != "reset":
                self._v("[iface] LRESET# asserted; INTERFACE.md says it is held high", iface=True)
                self.resets += 1
            self._reset_fsm()
            self.state = "reset"
            self.tgt_oe = 0
            self._sched.clear()
            self._prev_lclk = lclk
            return
        if self.state == "reset":
            self.state = "idle"

        rise = lclk and not self._prev_lclk
        if lclk:
            self._high_run += 1
            if self._high_run == 2:
                self._v("[iface] LCLK high for more than 1 chip cycle", iface=True)
        else:
            self._high_run = 0
        self._prev_lclk = lclk
        if not rise:
            return

        self.lclk_n += 1
        if self._last_rise is not None:
            period = self.cycle - self._last_rise
            if period < 2:
                self._v(f"[spec 10.1/PCI 4.2.3] LCLK period {period} cycles < 30 ns")
            elif period < 6:
                self._v(f"[iface] LCLK rise-to-rise {period} cycles < 6", iface=True)
        self._last_rise = self.cycle
        # Setup: sampled levels must have been stable before the rising edge (PCI Tsu 7 ns;
        # at 20 ns resolution a change in the rise cycle itself is a setup of 0).
        # Spec: every sampled level (host or target) is stable for >= setup_spec cycles.
        # Interface: host-driven levels (LFRAME#, LAD when the host drives it) for >= setup_iface.
        host_lad = (oe & LAD_MASK) == LAD_MASK
        checks = [(self.setup_spec, "[spec PCI Tsu]", lambda h: h[:2])]
        if self.strict:
            checks.append((self.setup_iface, "[iface]",
                           (lambda h: h[:2]) if host_lad else (lambda h: h[1])))
        for need, tag, key in checks:
            for back in range(1, need + 1):
                if len(self._hist) > back and key(self._hist[-1 - back]) != key(self._hist[-1]):
                    self._v(f"{tag} LAD/LFRAME# changed {back - 1} cycle(s) before the LCLK rise "
                            f"(setup < {need} cycles): {self._hist[-1 - back][:2]} -> {self._hist[-1][:2]}")
                    break
        self._clock(lad, lframe, oe & LAD_MASK)

    # One LPC clock: LAD/LFRAME# sampled at the rising edge; host_oe = chip's LAD enables.
    def _clock(self, lad: int, lframe: int, host_oe: int) -> None:
        st = self.state
        target_owned = st in ("sync", "rdata", "ttar")

        if lframe == 0:
            if st not in ("idle", "frame", "ignore"):
                # LFRAME# active in the middle of a cycle: an abort (4.2.1.13)
                self.abort_ctx = st
                if self.txn is not None and self.txn.result == "open":
                    self.txn.result = "abort"
                    self.txn.end_cycle = self.cycle
                    self.log.append(self.txn)
                self._iface_abort_check(st)
                self.txn = None
            if st != "frame":
                self.frame_run = []
            if self.tgt_oe or any(v[1] for v in self._sched.values()):
                # 4.2.1.11: stop driving LAD on the next clock
                self._sched.clear()
                self._drive_at(self.cycle + self._delay(), None)
            self.tgt_queue = []
            self.frame_run.append((lad, host_oe))
            self.state = "frame"
            return

        if st == "frame":
            self._end_frame(lad, host_oe)
            return
        if st in ("idle", "ignore"):
            return

        host_field = st in ("cyctype", "addr", "wdata", "htar1")
        if host_field and host_oe != 0xF:
            self._v(f"[spec 4.2.1] host field {st} not driven by the host (oe={host_oe:04b})")
        if target_owned and host_oe:
            self._v(f"[spec 4.2.1.4] host drives LAD (oe={host_oe:04b}) in target phase {st}")

        if st == "cyctype":
            self._cyctype(lad)
        elif st == "addr":
            self.nib.append(lad)
            if len(self.nib) == (4 if self.txn.kind == "io" else 8):
                a = 0
                for n in self.nib:          # most significant nibble first (4.2.1.5)
                    a = (a << 4) | n
                self.txn.addr = a
                self.nib = []
                self.state = "wdata" if self.txn.write else "htar1"
        elif st == "wdata":
            self.nib.append(lad)
            if len(self.nib) == 2:
                self.txn.data = self.nib[0] | (self.nib[1] << 4)  # LSN first (4.2.1.7)
                self.nib = []
                self.state = "htar1"
        elif st == "htar1":
            if lad != 0xF:
                self._v(f"[spec 4.2.1.4] host TAR clock 1 must be 1111, got {lad:04b}")
            self.state = "htar2"
        elif st == "htar2":
            if host_oe:
                self._v(f"[spec 4.2.1.4] host must tri-state LAD on TAR clock 2 (oe={host_oe:04b})")
            if lad != 0xF:
                self._v(f"[spec 4.2.1.4] LAD not 1111 on host TAR clock 2: {lad:04b}")
            self._start_sync()
        elif st == "sync":
            self._sync_clock(lad)
        elif st == "rdata":
            self.read_nibs.append(lad)
            if len(self.read_nibs) == 2:
                self._advance_target()
                self.state = "ttar"
                self.nib = []
            else:
                self._advance_target()
        elif st == "ttar":
            self.nib.append(lad)
            if len(self.nib) == 1:
                if lad != 0xF:
                    self._v(f"[spec 4.2.1.4] target TAR clock 1 must be 1111, got {lad:04b}")
                self._advance_target()       # release for TAR clock 2
            else:
                if lad != 0xF:
                    self._v(f"[spec 4.2.1.4] LAD not 1111 on target TAR clock 2: {lad:04b}")
                self.txn.end_cycle = self.cycle
                self.log.append(self.txn)
                self.txn = None
                self.state = "idle"

    def _delay(self) -> int:
        return (self.plan.delay if self.plan else self.default_plan.delay)

    def _end_frame(self, lad: int, host_oe: int) -> None:
        run = self.frame_run
        start = run[-1][0]          # START is valid on the last LFRAME#-low clock (4.2.1.1)
        if self.abort_ctx is not None:
            if len(run) < 4:
                self._v(f"[spec 4.2.1.13] abort: LFRAME# low for {len(run)} clocks, at least 4 required")
            elif not any(r == (0xF, 0xF) for r in run[:4]):
                self._v("[spec 4.2.1.13] abort: host did not drive LAD=1111 by the 4th LFRAME#-low clock")
            if start != 0xF:
                self._v(f"[spec 4.2.1.13] abort must end with LAD=1111 and LFRAME# high for a clock; "
                        f"last START was {start:04b}")
            if self.strict:
                if len(run) != 4:
                    self._v(f"[iface] abort: LFRAME# low {len(run)} clocks, INTERFACE.md says 4", iface=True)
                else:
                    if any(r[1] for r in run[:3]) or run[3][1] != 0xF:
                        self._v("[iface] abort: LAD must be released on clocks 1-3 and driven on 4 "
                                f"(oe {[f'{r[1]:04b}' for r in run]})", iface=True)
            self.abort_ctx = None
            self.state = "idle"
            if self.strict and (lad != 0xF or host_oe != 0xF):
                self._v(f"[iface] clock after an abort: LAD={lad:04b} oe={host_oe:04b}, "
                        "INTERFACE.md says LAD driven 1111", iface=True)
            return
        if any(r[1] != 0xF for r in run):
            self._v(f"[spec 4.2.1.1] START not driven by the host (oe {[f'{r[1]:04b}' for r in run]})")
        if self.strict and len(run) != 1:
            self._v(f"[iface] LFRAME# low {len(run)} clocks at START, INTERFACE.md says 1", iface=True)
        if start == 0xF:
            self.state = "idle"
            return
        if start != 0b0000:
            if start in (0b0010, 0b0011, 0b1101, 0b1110):
                self._v(f"[iface] START {start:04b} (bus master / firmware memory) is outside the "
                        "declared subset", iface=True)
            else:
                self._v(f"[spec 4.2.1.1] reserved START value {start:04b}")
            self.state = "ignore"       # 4.2.1.1: ignore until LFRAME# goes active again
            return
        # This clock (LFRAME# high) is CYCTYPE+DIR.
        if host_oe != 0xF:
            self._v(f"[spec 4.2.1.2] CYCTYPE not driven by the host (oe={host_oe:04b})")
        self._cyctype(lad)

    def _cyctype(self, lad: int) -> None:
        typ, wr, b0 = lad >> 2, (lad >> 1) & 1, lad & 1
        if b0:
            self._v(f"[spec 4.2.1.2] CYCTYPE+DIR bit 0 must be driven 0 by the host: {lad:04b}")
        if typ == 0b11:
            self._v(f"[spec 4.2.1.2] reserved CYCTYPE {lad:04b}")
            self.state = "ignore"
            return
        if typ == 0b10:
            self._v(f"[iface] DMA CYCTYPE {lad:04b} is outside the declared subset", iface=True)
            self.state = "ignore"
            return
        self.txn = Txn(kind=CYCTYPE_NAMES[typ], write=bool(wr), addr=0, data=None,
                       start_cycle=self.cycle)
        self.nib = []
        self.state = "addr"

    # ---------------------------------------------------------------- target side
    def _regs(self, kind: str) -> Dict[int, int]:
        return self.io if kind == "io" else self.mem

    def read_value(self, kind: str, addr: int) -> int:
        return self._regs(kind).get(addr, self.default_byte(kind, addr))

    def _start_sync(self) -> None:
        self.plan = self.plans.pop(0) if self.plans else self.default_plan
        p = self.plan
        assert 1 <= p.delay <= 5
        self.undef_sync = self.undef_consec = 0
        self.wait_kind = None
        self.read_nibs = []
        q: List[Optional[int]] = [p.wait_code] * p.waits
        if not p.respond:
            q = []
        elif p.reserved is not None:
            q += [p.reserved] * 64
        else:
            q.append(p.final)
            if not self.txn.write:
                v = self.read_value(self.txn.kind, self.txn.addr)
                q += [v & 0xF, v >> 4]                   # LSN first
            q += [0xF, None]                             # target TAR: 1111, then release
        self.tgt_queue = q
        self.state = "sync"
        self._advance_target()

    def _advance_target(self) -> None:
        if self.tgt_queue:
            self._drive_at(self.cycle + self._delay(), self.tgt_queue.pop(0))

    def _sync_clock(self, lad: int) -> None:
        self.txn.sync_clocks.append(lad)
        if lad in (SYNC_SHORT, SYNC_LONG):
            if self.wait_kind is not None and lad != self.wait_kind:
                self._v("[spec 4.2.1.8] wait SYNC type changed within a cycle")
            self.wait_kind = lad
            self.undef_consec = 0
            self._advance_target()
            return
        if lad in (SYNC_READY, SYNC_ERROR):
            self.txn.result = "ready" if lad == SYNC_READY else "error"
            if self.txn.write:
                if lad == SYNC_READY:
                    self._regs(self.txn.kind)[self.txn.addr] = self.txn.data
                self.state = "ttar"
                self.nib = []
            else:
                self.txn.data = self.read_value(self.txn.kind, self.txn.addr)
                self.state = "rdata"
            self._advance_target()
            return
        # undefined (reserved) SYNC; 1111 is also what the pull-ups give when nobody answers
        self.undef_sync += 1
        self.undef_consec += 1
        self._advance_target()
        if self.strict and self.undef_sync == 4:
            self._v(f"[iface] {self.undef_sync} undefined SYNC clocks and no abort; "
                    "INTERFACE.md says the host aborts on the 3rd", iface=True)
        if self.undef_sync == 64:
            self._v("[spec 4.2.1.9] host never aborts a cycle with no valid SYNC (bus hung)")
            self.state = "ignore"

    def _iface_abort_check(self, st: str) -> None:
        """Called on the first LFRAME#-low clock inside a cycle."""
        # The spec lets the host abort at any time (4.2.1.13, "soft reset"), so only the
        # declared policy is checked here.
        if not self.strict:
            return
        if st != "sync":
            self._v(f"[iface] abort in phase {st}; INTERFACE.md aborts only on SYNC time-out", iface=True)
        elif self.undef_sync != 3:
            self._v(f"[iface] abort after {self.undef_sync} undefined SYNC clocks; INTERFACE.md "
                    "says the 3rd", iface=True)

    # ---------------------------------------------------------------- helpers
    def idle(self) -> bool:
        return self.state in ("idle", "ignore")


# ---------------------------------------------------------------------- scoreboard
@dataclass
class Req:
    """One cycle the test asks the host to run."""
    kind: str                 # "io" or "mem"
    write: bool
    addr: int
    data: int = 0

    def host_bytes(self) -> List[int]:
        """The bytes INTERFACE.md says to push to lane 2's host RX FIFO."""
        c = (0x00 if self.kind == "io" else 0x40) | (0x20 if self.write else 0x00)
        n = 2 if self.kind == "io" else 4
        b = [c] + [(self.addr >> (8 * k)) & 0xFF for k in range(n - 1, -1, -1)]
        return b + ([self.data] if self.write else [])

    def __str__(self) -> str:
        w = 4 if self.kind == "io" else 8
        return (f"{'W' if self.write else 'R'} {self.kind} 0x{self.addr:0{w}x}"
                + (f" <- 0x{self.data:02x}" if self.write else ""))


STATUS_READY, STATUS_ERROR, STATUS_ABORT = 0x08, 0x0A, 0x0C


class Scoreboard:
    """Expected outcome of each cycle, from the request and the target's plan, kept against a
    shadow copy of the target's registers (so it does not trust the model's own state).
    Policy of this target: a write that ends with the error SYNC is not stored."""

    def __init__(self, model: LpcPeripheral):
        self.model = model
        self.shadow: Dict[Tuple[str, int], int] = {}
        self.checked = 0

    def check(self, req: Req, plan: Plan, status: int, data: Optional[int],
              logged: Optional[Txn]) -> List[str]:
        errs: List[str] = []
        key = (req.kind, req.addr)
        cur = self.shadow.get(key, self.model.default_byte(req.kind, req.addr))
        if not plan.respond or plan.reserved is not None:
            exp_status, exp_result = STATUS_ABORT, "abort"
            exp_data = 0x0F if not plan.respond else plan.reserved
        elif plan.final == SYNC_ERROR:
            exp_status, exp_data, exp_result = STATUS_ERROR, (None if req.write else cur), "error"
        else:
            exp_status, exp_data, exp_result = STATUS_READY, (None if req.write else cur), "ready"
            if req.write:
                self.shadow[key] = req.data
        if status != exp_status:
            errs.append(f"{req}: host status 0x{status:02x}, expected 0x{exp_status:02x}")
        if exp_data is not None and data != exp_data:
            errs.append(f"{req}: host data {data if data is None else hex(data)}, expected 0x{exp_data:02x}")
        if logged is None:
            errs.append(f"{req}: the peripheral decoded no cycle")
        else:
            if (logged.kind, logged.write, logged.addr) != (req.kind, req.write, req.addr):
                errs.append(f"{req}: peripheral decoded {'W' if logged.write else 'R'} {logged.kind} "
                            f"0x{logged.addr:x} (CYCTYPE or address nibble order)")
            if req.write and logged.data != req.data:
                errs.append(f"{req}: peripheral received data {logged.data if logged.data is None else hex(logged.data)} (data nibble order)")
            if logged.result != exp_result:
                errs.append(f"{req}: peripheral saw result {logged.result}, expected {exp_result}")
        self.checked += 1
        return errs


def random_plan(rng: random.Random, *, abort_cases: bool = True) -> Plan:
    r = rng.random()
    delay = rng.randint(1, 5)
    if abort_cases and r < 0.08:
        return Plan(respond=False, delay=delay)
    if abort_cases and r < 0.13:
        reserved = rng.choice([0b0001, 0b0010, 0b0011, 0b0100, 0b0111,
                               0b1000, 0b1011, 0b1100, 0b1101, 0b1110])
        return Plan(waits=rng.randint(0, 2), reserved=reserved, delay=delay)
    if rng.random() < 0.6:
        waits, code = 0, SYNC_SHORT
    elif rng.random() < 0.6:
        waits, code = rng.randint(1, 8), SYNC_SHORT      # 4.2.1.9: at most 8 short waits
    else:
        waits, code = rng.randint(1, 20), SYNC_LONG
    final = SYNC_ERROR if rng.random() < 0.15 else SYNC_READY
    return Plan(waits=waits, wait_code=code, final=final, delay=delay)


def random_req(rng: random.Random, used: List[Tuple[str, int]]) -> Req:
    """Random cycle; half the time it revisits an address used before, so reads see writes."""
    if used and rng.random() < 0.5:
        kind, addr = rng.choice(used)
    else:
        kind = rng.choice(["io", "mem"])
        addr = rng.getrandbits(16 if kind == "io" else 32)
        used.append((kind, addr))
    return Req(kind, rng.random() < 0.5, addr, rng.getrandbits(8))
