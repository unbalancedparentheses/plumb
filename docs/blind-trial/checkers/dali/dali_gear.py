"""Independent DALI control-gear model for the blind trial (checker side).

Written from public descriptions of IEC 62386-101 Ed. 2.0 (2014) and IEC 62386-102/103,
as quoted in vendor application notes (see CHECKER_NOTES.md for the sources and every
number used). It has not seen the implementer's firmware or notes.

The model is cycle based. Each simulated clock cycle the test calls

    gear_low = gear.tick(cycle, chip_low)

where `chip_low` is True while the control device (Plumb) pulls the bus low during that
cycle, and `gear_low` is True while the gear pulls it low. The bus is wired-AND:
`bus = not (chip_low or gear_low)`, idle high.

The gear:
  * decodes forward frames from the control device's line and checks them against the
    single-master transmitter timing of IEC 62386-101 (half-bit 366.7..466.7 us, double
    half-bit 733.3..933.3 us, stop condition >= 2.45 ms), Manchester bi-phase coding
    ('1' = low then high, '0' = high then low), the start bit, MSB-first 16/24-bit frame
    size, and the settling times between frames;
  * decodes the address and opcode (IEC 62386-102 for 16-bit frames, 103 for 24-bit);
  * answers each valid forward frame according to a plan the test queues: no answer, an
    8-bit backward frame at a chosen settling time (5.5..10.5 ms) and half-bit length
    (nominal +-10 %, optional per-half-bit jitter), or a corrupted backward frame;
  * reports every violation with the cycle number at which it was detected.
"""
from __future__ import annotations

import random
from collections import deque
from dataclasses import dataclass, field
from typing import Deque, Dict, List, Optional, Tuple

# ---------------------------------------------------------------------------------------
# Spec numbers, in microseconds (IEC 62386-101:2014; sources in CHECKER_NOTES.md)
# ---------------------------------------------------------------------------------------
TE_US = 1e6 / 2400.0                      # half-bit, 416.67 us (1200 bit/s)

# Single-master transmitter bit timing (101 Table 17 as quoted by Renesas R01AN4653/R01AN5396)
TX_HALF_MIN_US, TX_HALF_MAX_US = 366.7, 466.7
TX_DOUBLE_MIN_US, TX_DOUBLE_MAX_US = 733.3, 933.3
TX_STOP_MIN_US = 2450.0                   # stop condition a transmitter must leave

# Receiver bit timing (101 Tables 18/19): what a receiver must accept
RX_HALF_MIN_US, RX_HALF_MAX_US = 333.3, 500.0
RX_DOUBLE_MIN_US, RX_DOUBLE_MAX_US = 666.7, 1000.0
RX_STOP_US = 2400.0                       # idle this long ends a frame at a receiver

# Settling times (101 Table 18, single master; Microchip TB3200; Beckhoff)
SETTLE_FB_MIN_US, SETTLE_FB_MAX_US = 5500.0, 10500.0    # forward -> backward
SETTLE_FF_MIN_US = 13500.0                              # forward -> next forward
SETTLE_BF_MIN_US = 2400.0                               # backward -> next forward
SEND_TWICE_MAX_US = 100000.0                            # both frames of a send-twice command

# Corrupted backward frame (101 Ed2 9.5.2): an active (low) phase of 1.3..2.0 ms
CORRUPT_LOW_MIN_US, CORRUPT_LOW_MAX_US = 1300.0, 2000.0

FORWARD_SIZES = (16, 24)                  # 20 and 32 are reserved, others proprietary


@dataclass
class Violation:
    cycle: int
    rule: str
    msg: str
    severity: str = "error"               # "error" fails a test; "warning" is reported only

    def __str__(self) -> str:
        return f"[{self.severity}] cycle {self.cycle}: {self.rule}: {self.msg}"


@dataclass
class AnswerPlan:
    """What the gear does after the next valid forward frame."""
    kind: str = "none"                    # none | valid | corrupt_spec | corrupt_short |
    #                                       corrupt_long | corrupt_timing
    data: int = 0x00                      # backward-frame byte (valid answers)
    settle_us: float = 8000.0             # from the end of the forward frame's last bit
    scale: float = 1.0                    # half-bit = scale x Te
    jitter: float = 0.0                   # extra per-half-bit spread, fraction of Te
    seed: int = 0


@dataclass
class ForwardFrame:
    start: int                            # cycle of the start bit's falling edge
    end: int = 0                          # cycle the last bit ends (nominal)
    last_edge: int = 0
    bits: List[int] = field(default_factory=list)       # data bits, MSB first, no start bit
    data: bytes = b""
    valid: bool = False
    halves_us: List[float] = field(default_factory=list)
    violations: List[Violation] = field(default_factory=list)
    decoded: Dict[str, object] = field(default_factory=dict)
    plan: Optional[AnswerPlan] = None
    bf_start: Optional[int] = None
    bf_end: Optional[int] = None


# ---------------------------------------------------------------------------------------
# Address / opcode decoding (IEC 62386-102 for control gear, 103 for control devices)
# ---------------------------------------------------------------------------------------
GEAR_CMDS: Dict[int, str] = {
    0x00: "OFF", 0x01: "UP", 0x02: "DOWN", 0x03: "STEP UP", 0x04: "STEP DOWN",
    0x05: "RECALL MAX LEVEL", 0x06: "RECALL MIN LEVEL", 0x07: "STEP DOWN AND OFF",
    0x08: "ON AND STEP UP", 0x09: "ENABLE DAPC SEQUENCE", 0x0A: "GO TO LAST ACTIVE LEVEL",
    0x20: "RESET", 0x21: "STORE ACTUAL LEVEL IN DTR0", 0x22: "SAVE PERSISTENT VARIABLES",
    0x23: "SET OPERATING MODE", 0x24: "RESET MEMORY BANK", 0x25: "IDENTIFY DEVICE",
    0x2A: "SET MAX LEVEL", 0x2B: "SET MIN LEVEL", 0x2C: "SET SYSTEM FAILURE LEVEL",
    0x2D: "SET POWER ON LEVEL", 0x2E: "SET FADE TIME", 0x2F: "SET FADE RATE",
    0x30: "SET EXTENDED FADE TIME", 0x80: "SET SHORT ADDRESS", 0x81: "ENABLE WRITE MEMORY",
    0x90: "QUERY STATUS", 0x91: "QUERY CONTROL GEAR PRESENT", 0x92: "QUERY LAMP FAILURE",
    0x93: "QUERY LAMP POWER ON", 0x94: "QUERY LIMIT ERROR", 0x95: "QUERY RESET STATE",
    0x96: "QUERY MISSING SHORT ADDRESS", 0x97: "QUERY VERSION NUMBER",
    0x98: "QUERY CONTENT DTR0", 0x99: "QUERY DEVICE TYPE", 0x9A: "QUERY PHYSICAL MINIMUM",
    0x9B: "QUERY POWER FAILURE", 0x9C: "QUERY CONTENT DTR1", 0x9D: "QUERY CONTENT DTR2",
    0x9E: "QUERY OPERATING MODE", 0x9F: "QUERY LIGHT SOURCE TYPE", 0xA0: "QUERY ACTUAL LEVEL",
    0xA1: "QUERY MAX LEVEL", 0xA2: "QUERY MIN LEVEL", 0xA3: "QUERY POWER ON LEVEL",
    0xA4: "QUERY SYSTEM FAILURE LEVEL", 0xA5: "QUERY FADE TIME/FADE RATE",
    0xA6: "QUERY MANUFACTURER SPECIFIC MODE", 0xA7: "QUERY NEXT DEVICE TYPE",
    0xA8: "QUERY EXTENDED FADE TIME", 0xAA: "QUERY CONTROL GEAR FAILURE",
    0xC0: "QUERY GROUPS 0-7", 0xC1: "QUERY GROUPS 8-15", 0xC2: "QUERY RANDOM ADDRESS (H)",
    0xC3: "QUERY RANDOM ADDRESS (M)", 0xC4: "QUERY RANDOM ADDRESS (L)",
    0xC5: "READ MEMORY LOCATION", 0xFF: "QUERY EXTENDED VERSION NUMBER",
}
for _i in range(16):
    GEAR_CMDS[0x10 + _i] = f"GO TO SCENE {_i}"
    GEAR_CMDS[0x40 + _i] = f"SET SCENE {_i}"
    GEAR_CMDS[0x50 + _i] = f"REMOVE FROM SCENE {_i}"
    GEAR_CMDS[0x60 + _i] = f"ADD TO GROUP {_i}"
    GEAR_CMDS[0x70 + _i] = f"REMOVE FROM GROUP {_i}"
    GEAR_CMDS[0xB0 + _i] = f"QUERY SCENE LEVEL {_i}"

SPECIAL_CMDS: Dict[int, str] = {
    0xA1: "TERMINATE", 0xA3: "DTR0", 0xA5: "INITIALISE", 0xA7: "RANDOMISE", 0xA9: "COMPARE",
    0xAB: "WITHDRAW", 0xAD: "PING", 0xB1: "SEARCHADDRH", 0xB3: "SEARCHADDRM",
    0xB5: "SEARCHADDRL", 0xB7: "PROGRAM SHORT ADDRESS", 0xB9: "VERIFY SHORT ADDRESS",
    0xBB: "QUERY SHORT ADDRESS", 0xC1: "ENABLE DEVICE TYPE", 0xC3: "DTR1", 0xC5: "DTR2",
    0xC7: "WRITE MEMORY LOCATION", 0xC9: "WRITE MEMORY LOCATION - NO REPLY",
}
# Commands that a gear answers (a query); the rest never produce a backward frame.
ANSWERING_GEAR_CMDS = set(range(0x90, 0xC6)) | {0xFF}
ANSWERING_SPECIALS = {0xA9, 0xB9, 0xBB, 0xC7}
# Configuration commands that must be sent twice within 100 ms.
SEND_TWICE_GEAR_CMDS = set(range(0x20, 0x82))
SEND_TWICE_SPECIALS = {0xA5, 0xA7}


def decode_forward(data: bytes) -> Dict[str, object]:
    """Decode the address and opcode of a forward frame."""
    out: Dict[str, object] = {"size": 8 * len(data), "raw": data.hex()}
    if len(data) == 2:
        a, op = data
        if 0xA0 <= a <= 0xDF:
            if a & 1 and a in SPECIAL_CMDS:
                out.update(kind="special", name=SPECIAL_CMDS[a], operand=op,
                           answer_expected=a in ANSWERING_SPECIALS,
                           send_twice=a in SPECIAL_CMDS and a in SEND_TWICE_SPECIALS)
            else:
                out.update(kind="reserved special", code=a, operand=op,
                           answer_expected=False, send_twice=False)
            return out
        if a & 0x80 == 0:
            out["address"] = f"short {(a >> 1) & 0x3F}"
        elif a & 0xE0 == 0x80:
            out["address"] = f"group {(a >> 1) & 0x0F}"
        elif a & 0xFE == 0xFE:
            out["address"] = "broadcast"
        elif a & 0xFE == 0xFC:
            out["address"] = "broadcast unaddressed"
        else:
            out["address"] = f"reserved 0x{a:02x}"
        if a & 1 == 0:
            out.update(kind="DAPC", level=op, answer_expected=False, send_twice=False)
        else:
            out.update(kind="command", opcode=op, name=GEAR_CMDS.get(op, f"0x{op:02x}"),
                       answer_expected=op in ANSWERING_GEAR_CMDS,
                       send_twice=op in SEND_TWICE_GEAR_CMDS)
        return out
    if len(data) == 3:
        a, inst, op = data
        if a == 0xC1:
            out.update(kind="special (103)", code=inst, operand=op)
            return out
        if a & 0x80 == 0:
            out["address"] = f"device short {(a >> 1) & 0x3F}"
        elif a & 0xC0 == 0x80:
            out["address"] = f"device group {(a >> 1) & 0x1F}"
        elif a == 0xFF:
            out["address"] = "device broadcast"
        elif a == 0xFD:
            out["address"] = "device broadcast unaddressed"
        else:
            out["address"] = f"reserved 0x{a:02x}"
        if a & 1 == 0:
            out.update(kind="event (103)", event_bits=((a & 0x7F) << 16) | (inst << 8) | op)
            return out
        if inst == 0xFE:
            out["instance"] = "device"
        elif inst == 0xFF:
            out["instance"] = "broadcast instances"
        elif inst & 0xE0 == 0x00:
            out["instance"] = f"number {inst & 0x1F}"
        elif inst & 0xE0 == 0x80:
            out["instance"] = f"group {inst & 0x1F}"
        elif inst & 0xE0 == 0xC0:
            out["instance"] = f"type {inst & 0x1F}"
        else:
            out["instance"] = f"other 0x{inst:02x}"
        out.update(kind="command (103)", opcode=op)
        return out
    out["kind"] = "non-standard size"
    return out


# ---------------------------------------------------------------------------------------
# Backward-frame generation (shared by the gear model and by negative self-tests)
# ---------------------------------------------------------------------------------------
def manchester_halves(bits: List[int]) -> List[int]:
    """Bus level per half-bit: '1' = low then high, '0' = high then low."""
    out: List[int] = []
    for b in bits:
        out += [0, 1] if b else [1, 0]
    return out


def halves_to_transitions(start: int, halves: List[int], durations: List[int]) -> List[Tuple[int, bool]]:
    """(cycle, low) transitions for a list of half-bit levels; ends released (high).
    The nominal end of the last half bit is appended as (t, False) if the line is already high
    there, so the last element's cycle is always the end of the frame."""
    trans: List[Tuple[int, bool]] = []
    t = start
    level = 1
    for lv, d in zip(halves, durations):
        if lv != level:
            trans.append((t, lv == 0))
            level = lv
        t += d
    trans.append((t, False))
    return trans


class DaliGear:
    """Control gear on a logic-level DALI bus (1 = idle/high, 0 = active/low)."""

    def __init__(self, clk_hz: float = 50e6, log=None, name: str = "gear"):
        self.clk_hz = clk_hz
        self.log = log
        self.name = name
        c = self.us
        self.te = c(TE_US)
        self.tx_half = (c(TX_HALF_MIN_US), c(TX_HALF_MAX_US))
        self.tx_double = (c(TX_DOUBLE_MIN_US), c(TX_DOUBLE_MAX_US))
        self.rx_half = (c(RX_HALF_MIN_US), c(RX_HALF_MAX_US))
        self.rx_double = (c(RX_DOUBLE_MIN_US), c(RX_DOUBLE_MAX_US))
        self.rx_stop = c(RX_STOP_US)
        self.tx_stop = c(TX_STOP_MIN_US)
        self.settle_ff = c(SETTLE_FF_MIN_US)
        self.settle_bf = c(SETTLE_BF_MIN_US)

        self.plans: Deque[AnswerPlan] = deque()
        self.frames: List[ForwardFrame] = []
        self.violations: List[Violation] = []

        self.prev_chip = False
        self.cur: Optional[ForwardFrame] = None
        self.edges: List[Tuple[int, bool]] = []          # (cycle, chip_low) of current frame
        self.close_at: Optional[int] = None
        self.last_frame_end: Optional[int] = None       # end of the last frame on the bus
        self.last_frame_kind: Optional[str] = None      # "forward" | "backward"
        self.last_ff_end: Optional[int] = None

        self.sched: Deque[Tuple[int, bool]] = deque()
        self.next_change = 1 << 62
        self.gear_low = False
        self.tx_frame: Optional[ForwardFrame] = None    # frame whose answer is on the bus
        self.tx_busy_until = -1

    # ----------------------------------------------------------------------------- utils
    def us(self, t_us: float) -> int:
        return int(round(t_us * self.clk_hz / 1e6))

    def to_us(self, cycles: float) -> float:
        return cycles * 1e6 / self.clk_hz

    def _violate(self, cycle: int, rule: str, msg: str, severity: str = "error",
                 frame: Optional[ForwardFrame] = None) -> None:
        v = Violation(cycle, rule, msg, severity)
        self.violations.append(v)
        if frame is not None:
            frame.violations.append(v)
        if self.log:
            (self.log.error if severity == "error" else self.log.warning)(f"{self.name}: {v}")

    def queue(self, plan: AnswerPlan) -> None:
        self.plans.append(plan)

    def errors(self) -> List[Violation]:
        return [v for v in self.violations if v.severity == "error"]

    # ----------------------------------------------------------------------------- tick
    def tick(self, cycle: int, chip_low: bool) -> bool:
        if chip_low != self.prev_chip:
            self._chip_edge(cycle, chip_low)
            self.prev_chip = chip_low
        elif self.close_at is not None and cycle >= self.close_at:
            self._close_frame(cycle)
        if cycle >= self.next_change:
            while self.sched and self.sched[0][0] <= cycle:
                _, self.gear_low = self.sched.popleft()
            self.next_change = self.sched[0][0] if self.sched else 1 << 62
        return self.gear_low

    def finish(self, cycle: int) -> None:
        """End of simulation: close an open frame and flag a stuck bus."""
        if self.prev_chip:
            self._violate(cycle, "bus-stuck", "control device still pulls the bus low at the end")
        if self.cur is not None:
            self._close_frame(max(cycle, self.close_at or cycle))

    # ----------------------------------------------------------------------------- receive
    def _chip_edge(self, cycle: int, low: bool) -> None:
        # Activity of the control device while our backward frame is on the bus is a collision
        # (a single-master control device must stay silent until the backward frame is over).
        if self.tx_frame is not None and cycle <= self.tx_busy_until:
            self._violate(cycle, "collision",
                          f"control device {'pulls' if low else 'releases'} the bus during the "
                          f"backward frame (started {self.tx_frame.bf_start})", frame=self.tx_frame)
        if self.close_at is not None and cycle >= self.close_at:
            self._close_frame(cycle)
        if self.cur is None:
            if not low:
                return                       # a release outside a frame (after a collision)
            self._start_frame(cycle)
        self.edges.append((cycle, low))
        self.close_at = None if low else cycle + self.rx_stop

    def _start_frame(self, cycle: int) -> None:
        f = ForwardFrame(start=cycle)
        self.cur = f
        self.edges = []
        if self.last_frame_end is not None:
            gap = cycle - self.last_frame_end
            if gap < self.tx_stop:
                self._violate(cycle, "stop-condition",
                              f"bus idle only {self.to_us(gap):.1f} us after the previous frame "
                              f"(stop condition >= {TX_STOP_MIN_US} us)", frame=f)
            if self.last_frame_kind == "backward" and gap < self.settle_bf:
                self._violate(cycle, "settling-bf-ff",
                              f"forward frame {self.to_us(gap):.1f} us after a backward frame "
                              f"(>= {SETTLE_BF_MIN_US} us)", frame=f)
            elif self.last_frame_kind == "backward" and gap < self.settle_ff:
                self._violate(cycle, "settling-bf-ff-13.5",
                              f"forward frame {self.to_us(gap):.1f} us after a backward frame "
                              f"(< {SETTLE_FF_MIN_US} us; see CHECKER_NOTES ambiguity A3)",
                              severity="warning", frame=f)
        if self.last_ff_end is not None:
            gap = cycle - self.last_ff_end
            if gap < self.settle_ff:
                self._violate(cycle, "settling-ff-ff",
                              f"forward frame {self.to_us(gap):.1f} us after the previous forward "
                              f"frame (>= {SETTLE_FF_MIN_US} us)", frame=f)

    def _close_frame(self, now: int) -> None:
        f = self.cur
        self.cur = None
        self.close_at = None
        if f is None:
            return
        edges = self.edges
        self.edges = []
        self.frames.append(f)
        # every frame consumes one plan; only a valid frame is answered
        f.plan = self.plans.popleft() if self.plans else AnswerPlan()
        f.last_edge = edges[-1][0]
        halves: List[int] = []
        ok = True
        rx_ok = True
        for i in range(len(edges) - 1):
            c0, low0 = edges[i]
            c1, _ = edges[i + 1]
            d = c1 - c0
            f.halves_us.append(self.to_us(d))
            if self.tx_half[0] <= d <= self.tx_half[1]:
                n = 1
            elif self.tx_double[0] <= d <= self.tx_double[1]:
                n = 2
            else:
                ok = False
                self._violate(c1, "bit-timing",
                              f"{'low' if low0 else 'high'} phase of {self.to_us(d):.1f} us is neither a "
                              f"half bit ({TX_HALF_MIN_US}..{TX_HALF_MAX_US}) nor a double half bit "
                              f"({TX_DOUBLE_MIN_US}..{TX_DOUBLE_MAX_US})", frame=f)
                # classify with the wider receiver windows so decoding can continue
                if self.rx_half[0] <= d <= self.rx_half[1]:
                    n = 1
                elif self.rx_double[0] <= d <= self.rx_double[1]:
                    n = 2
                else:
                    rx_ok = False
                    break
            halves += [0 if low0 else 1] * n
        if not rx_ok:
            f.valid = False
            self._note_end(f, f.last_edge)
            return
        if len(halves) % 2:
            halves.append(1)                 # last bit '1': its high half runs into the stop
        bits: List[int] = []
        for k in range(0, len(halves), 2):
            pair = (halves[k], halves[k + 1])
            if pair == (0, 1):
                bits.append(1)
            elif pair == (1, 0):
                bits.append(0)
            else:
                ok = False
                bit_cycle = self._half_cycle(edges, k)
                self._violate(bit_cycle, "manchester",
                              f"bit {k // 2} has no mid-bit transition (halves {pair})", frame=f)
                bits.append(-1)
        if not bits or bits[0] != 1:
            ok = False
            self._violate(f.start, "start-bit", "frame does not begin with a '1' start bit", frame=f)
        data_bits = bits[1:]
        if len(data_bits) not in FORWARD_SIZES:
            ok = False
            self._violate(f.last_edge, "frame-size",
                          f"{len(data_bits)} data bits (forward frames are 16 or 24)", frame=f)
        f.bits = data_bits
        # nominal end of the last bit: a final '1' is high for the rest of its bit after the
        # mid-bit rising edge; a final '0' ends with its rising edge.
        f.end = f.last_edge + (self.te if bits and bits[-1] == 1 else 0)
        if ok and all(b in (0, 1) for b in data_bits) and len(data_bits) % 8 == 0:
            f.data = bytes(int("".join(map(str, data_bits[i:i + 8])), 2)
                           for i in range(0, len(data_bits), 8))
            f.decoded = decode_forward(f.data)
            f.valid = True
        self._note_end(f, f.end)
        if f.valid:
            if self.log:
                self.log.info(f"{self.name}: forward frame {f.data.hex()} at cycle {f.start}: {f.decoded}")
            self._answer(f)

    def _half_cycle(self, edges: List[Tuple[int, bool]], k: int) -> int:
        # cycle where half-bit k starts, assuming nominal half-bits from the first edge
        return edges[0][0] + k * self.te

    def _note_end(self, f: ForwardFrame, end: int) -> None:
        self.last_frame_end = end
        self.last_frame_kind = "forward"
        self.last_ff_end = end

    # ----------------------------------------------------------------------------- answer
    def _answer(self, f: ForwardFrame) -> None:
        plan = f.plan
        if plan.kind == "none":
            return
        rng = random.Random(plan.seed)
        start = f.end + self.us(plan.settle_us)

        def dur() -> int:
            j = rng.uniform(-plan.jitter, plan.jitter) if plan.jitter else 0.0
            return max(1, int(round(self.te * (plan.scale + j))))

        bits = [1] + [(plan.data >> (7 - i)) & 1 for i in range(8)]
        if plan.kind == "valid":
            halves = manchester_halves(bits)
            trans = halves_to_transitions(start, halves, [dur() for _ in halves])
        elif plan.kind == "corrupt_short":           # frame-size violation: 7 data bits
            halves = manchester_halves(bits[:8])
            trans = halves_to_transitions(start, halves, [dur() for _ in halves])
        elif plan.kind == "corrupt_long":            # frame-size violation: 9 data bits
            halves = manchester_halves(bits + [plan.data & 1 ^ 1])
            trans = halves_to_transitions(start, halves, [dur() for _ in halves])
        elif plan.kind == "corrupt_timing":          # one phase in the bit-timing-violation band
            halves = manchester_halves(bits)
            durs = [dur() for _ in halves]
            # stretch the low phase of the start bit: 1.2..1.4 ms is a bit timing violation
            durs[0] = self.us(rng.uniform(1200.0, 1400.0))
            trans = halves_to_transitions(start, halves, durs)
        elif plan.kind == "corrupt_spec":            # 101 Ed2 9.5.2 corrupted backward frame
            n_bits = rng.randint(1, 3)               # start bit + a few data bits, then 1.3..2 ms low
            halves = manchester_halves(bits[:n_bits])
            durs = [dur() for _ in halves]
            t_end = start + sum(durs)
            trans = halves_to_transitions(start, halves, durs)
            trans.pop()                              # drop the (t_end, release) end marker
            low_len = self.us(rng.uniform(CORRUPT_LOW_MIN_US, CORRUPT_LOW_MAX_US))
            if halves[-1] == 1:
                trans.append((t_end, True))
                trans.append((t_end + low_len, False))
            else:                                    # already low: extend the last low phase
                last_low_start = t_end - durs[-1]
                trans.append((last_low_start + low_len, False))
        else:
            raise ValueError(f"unknown answer kind {plan.kind}")
        f.bf_start = trans[0][0]
        f.bf_end = trans[-1][0]
        self.sched.extend(trans)
        self.next_change = self.sched[0][0]
        self.tx_frame = f
        self.tx_busy_until = f.bf_end
        self.last_frame_end = f.bf_end
        self.last_frame_kind = "backward"
        if self.log:
            self.log.info(f"{self.name}: answer {plan.kind} 0x{plan.data:02x} at cycle {f.bf_start} "
                          f"(settle {plan.settle_us:.0f} us, half-bit x{plan.scale:.3f}), "
                          f"ends {f.bf_end}")
