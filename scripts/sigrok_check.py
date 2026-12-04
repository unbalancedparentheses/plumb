#!/usr/bin/env python3
"""Decode Plumb's RTL test captures with sigrok's protocol decoders.

An outside check: decoders we did not write read the pins of the RTL simulation and must
report what the test expects. Each check also runs a negative control: one bit of the
waveform is inverted and the expected decode must then fail.

Usage:
  PLUMB_CAPTURE_DIR=build/captures make -C test SIM=verilator   # writes one VCD per test
  python3 scripts/sigrok_check.py [build/captures]              # needs sigrok-cli

Only the stretches where the lanes run (ui_in[7] = 0) are decoded: while a non-streaming host
command is in progress the lanes pause and uo_out shows the readback byte (docs/ISA.md), so a
peer on those pins would see that byte. Long protocol sessions use streaming mode instead.
"""
from __future__ import annotations

import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable, Dict, List, Optional

ROOT = Path(__file__).resolve().parent.parent
CYCLE_NS = 20  # one capture sample per chip clock, 50 MHz

Row = Dict[str, int]


def read_capture(path: Path) -> List[Row]:
    ids: Dict[str, str] = {}
    cur: Row = {}
    rows: List[Row] = []
    t_prev = None
    for line in path.read_text().splitlines():
        m = re.match(r"\$var wire 1 (\S+) (\S+) \$end", line)
        if m:
            ids[m.group(1)] = m.group(2)
            cur[m.group(2)] = 0
            continue
        if line.startswith("#"):
            t = int(line[1:]) // CYCLE_NS
            if t_prev is not None:
                rows.extend(dict(cur) for _ in range(t - t_prev))
            t_prev = t
        elif line[:1] in ("0", "1") and line[1:] in ids:
            cur[ids[line[1:]]] = int(line[0])
    return rows


def open_drain(k: int) -> Callable[[Row], int]:
    """Pad k as an open-drain line with a pull-up: low only while the chip pulls it low."""
    return lambda r: 0 if (r[f"uiooe{k}"] and not r[f"uioout{k}"]) else 1


def sig(name: str) -> Callable[[Row], int]:
    return lambda r: r[name]


@dataclass
class Check:
    name: str
    capture: str
    signals: Dict[str, Callable[[Row], int]]  # channel name -> value per cycle
    decoder: str  # sigrok -P argument with channel names
    expect: List[str]  # regexes that must match annotation lines, in order
    corrupt: str  # channel to corrupt in the negative control ("a+b": invert both together)
    bit: int  # cycles per bit, the width of the corruption
    annotations: Optional[str] = None
    note: str = ""
    forbid: List[str] = field(default_factory=lambda: [r"(?i)must be|error|mismatch|not long enough"])
    gaps: List[str] = field(default_factory=list)
    # where the inverted bit cell starts, in cycles after a mid-transfer edge (default: half a
    # bit, mid-cell to mid-cell). A decoder that samples at the bit centre can miss a window
    # that straddles it, so a check may align it with the edge (0: one whole cell inverted).
    corrupt_offset: Optional[int] = None


USB_LS = "usb_signalling:dp=p.dp:dm=p.dm:signalling=low-speed,usb_packet:signalling=low-speed"
# usb_packet reports "SYNC ERROR", "CRC5/CRC16 ERROR", "Invalid packet (shorter than ...)" and
# PID "UNKNOWN"; usb_signalling reports "Bit stuff error", and an SE0 outside a packet as
# "Keep-alive" (2 bit times) or "Reset" (longer). None may appear.
USB_FORBID = [r"(?i)error|invalid|unknown|keep-alive|reset"]

CHECKS = [
    Check("UART TX, uo0", "test_01_uart_tx_and_crossbar", {"tx": sig("uo0")},
          "uart:rx=p.tx:baudrate=6250000", [r"^uart-1: A5$", r"^uart-1: 3C$"], "tx", 8,
          annotations="uart=rx-data", note="8 cycles/bit at 50 MHz = 6.25 Mbaud"),
    Check("UART TX, crossbar copy on uo5", "test_01_uart_tx_and_crossbar", {"tx": sig("uo5")},
          "uart:rx=p.tx:baudrate=6250000", [r"^uart-1: A5$", r"^uart-1: 3C$"], "tx", 8,
          annotations="uart=rx-data"),
    Check("SPI mode 0 master, MOSI", "test_03_spi_master_full_duplex",
          {"clk": sig("uo1"), "mosi": sig("uo0"), "miso": sig("ui0"), "cs": sig("uo2")},
          "spi:clk=p.clk:mosi=p.mosi:miso=p.miso:cs=p.cs", [r"^spi-1: 9E$"], "mosi", 2,
          annotations="spi=mosi-data"),
    Check("SPI mode 0 master, MISO", "test_03_spi_master_full_duplex",
          {"clk": sig("uo1"), "mosi": sig("uo0"), "miso": sig("ui0"), "cs": sig("uo2")},
          "spi:clk=p.clk:mosi=p.mosi:miso=p.miso:cs=p.cs", [r"^spi-1: 6B$"], "miso", 2,
          annotations="spi=miso-data"),
    Check("I2C master, 100 kHz (open drain, slave modelled)", "test_04_i2c_open_drain_master",
          {"scl": sig("uio1"), "sda": sig("uio0")}, "i2c:scl=p.scl:sda=p.sda",
          [r"Start", r"Address write: 53", r"ACK", r"Stop", r"Start", r"Address write: 2D", r"NACK", r"Stop"],
          "sda", 250, note="SCL period 500 cycles = 10 us (100 kHz)"),
    Check("I2C master, 400 kHz (open drain, slave modelled)", "test_04b_i2c_fast_mode_400khz",
          {"scl": sig("uio1"), "sda": sig("uio0")}, "i2c:scl=p.scl:sda=p.sda",
          [r"Start", r"Address write: 53", r"ACK", r"Stop", r"Start", r"Address write: 53", r"ACK", r"Stop"],
          "sda", 125, note="rate words patched: SCL period 125 cycles = 2.5 us (400 kHz)"),
    Check("CAN 2.0A transmitter (wired-AND bus, receiver modelled)", "test_17_can20_open_drain_frame",
          {"can": sig("uio0")}, "can:can_rx=p.can:nominal_bitrate=500000",
          [r"Start of frame", r"Identifier: 1985 \(0x7c1\)", r"Data length code: 3",
           r"Data byte 0: 0x00", r"Data byte 1: 0xff", r"Data byte 2: 0x55", r"CRC-15 sequence",
           r"CRC delimiter: 1", r"ACK slot: ACK", r"ACK delimiter: 1", r"End of frame",
           r"Start of frame", r"Identifier: 291 \(0x123\)", r"Data byte 0: 0xff", r"CRC-15 sequence",
           r"CRC delimiter: 1", r"ACK slot: NACK", r"ACK delimiter: 1", r"End of frame"], "can", 100,
          forbid=[r"(?i)must be|error|mismatch|not long enough|invalid"],
          note="100 cycles/bit at 50 MHz = 500 kbit/s; frame 1 ACKed by the receiver, frame 2 not"),
    Check("SWD host: DPIDR read", "test_19_swd_host_reads_rp2040_dpidr",
          {"swclk": sig("uio1"), "swdio": sig("uio0")}, "swd:swclk=p.swclk:swdio=p.swdio",
          [r"IDCODE", r"OK", r"WAIT", r"IDCODE", r"OK"], "swdio", 18),
    Check("USB low speed: DATA0 -> ACK, IN -> 8-byte HID report", "test_13_usb_ls_8byte_hid_keyboard_report",
          {"dp": sig("uio0"), "dm": sig("uio1")}, USB_LS,
          [r"^usb_packet-1: DATA0 \[ 80 06 00 01 00 00 08 00 \]$", r"^usb_packet-1: ACK$",
           r"^usb_packet-1: IN ADDR 0 EP 1$", r"^usb_packet-1: DATA1 \[ 00 00 0B 00 00 00 00 00 \]$"],
          "dp+dm", 33, forbid=USB_FORBID, corrupt_offset=0,
          note="every packet, the chip's ACK and DATA1 included, with no SYNC, PID or CRC error"),
    Check("USB low speed: enumeration (SETUP, DATA0 -> ACK, IN -> DATA1 twice)",
          "test_08_usb_ls_bidirectional_hid_enumeration", {"dp": sig("uio0"), "dm": sig("uio1")}, USB_LS,
          [r"^usb_packet-1: SETUP ADDR 0 EP 0$", r"^usb_packet-1: DATA0 \[ 80 06 00 01 00 00 08 00 \]$",
           r"^usb_packet-1: ACK$", r"^usb_packet-1: IN ADDR 0 EP 1$", r"^usb_packet-1: DATA1 \[ FF \]$",
           r"^usb_packet-1: IN ADDR 0 EP 1$", r"^usb_packet-1: DATA1 \[ 04 \]$"],
          "dp+dm", 33, forbid=USB_FORBID, corrupt_offset=0),
    Check("WS2812B, two LEDs then one", "test_10_ws2812b_neopixel", {"din": sig("uo0")},
          "rgb_led_ws281x:din=p.din", [r": #13a6f0$", r": #c35a0f$", r"RESET", r": #7e8100$", r"RESET"],
          "din", 62, note="62 cycles/bit = 1.24 us, T0H 0.4 us, T1H 0.8 us, 24-bit GRB, reset 301 us"),
    Check("1-Wire master (open drain, slave modelled)", "test_11_onewire_single_pin_master",
          {"owr": sig("uio0")}, "onewire_link:owr=p.owr,onewire_network",
          [r"(?i)reset", r"Presence: true", r"ROM command: 0xcc 'Skip ROM'", r"Data: 0x5b"], "owr", 3500,
          note="standard speed: reset 500 us, 70 us slots, write-1 low 6 us, write-0 low 64 us"),
]

# Protocol census (docs/CENSUS.md, `make census`): one check per protocol that sigrok decodes.
WARN = [r"(?i)must be|error|mismatch|not long enough|invalid|short|excessive|warning"]
CHECKS += [
    Check("DMX512 transmitter, two packets", "test_census_dmx512", {"tx": sig("uo0")},
          "uart:rx=p.tx:baudrate=250000:stop_bits=2.0,dmx512",
          [r"BREAK", r"MARK AFTER BREAK", r"STARTCODE 0", r"CHANNEL 1: 16$", r"CHANNEL 2: 255$",
           r"CHANNEL 3: 128$", r"CHANNEL 4: 85$", r"CHANNEL 5: 1$", r"BREAK", r"MARK AFTER BREAK",
           r"STARTCODE 0", r"CHANNEL 1: 170$", r"CHANNEL 2: 15$"], "tx", 200, forbid=WARN, annotations="dmx512",
          note="250 kbit/s (200 cycles/bit), BREAK 176 us, MAB 16 us, BREAK to BREAK >= 1204 us"),
]

# census fork D (IR/RF)
CHECKS += [
    Check("NEC IR transmitter (envelope, active low)", "test_census_ir_nec", {"ir": sig("uo0")}, "ir_nec",
          [r"Leader code", r"Address: 0x59", r"Address#: 0xA6", r"Command: 0x16", r"Command#: 0xE9",
           r"Stop bit"], "ir", 28125, forbid=WARN,
          note="NEC: 9 ms / 4.5 ms leader, 562.5 us units, all exact to the cycle"),
    Check("RC-5 IR transmitter (envelope, active low)", "test_census_ir_rc5", {"ir": sig("uo0")}, "ir_rc5",
          [r"Startbit1: 1", r"Startbit2: 1", r"Togglebit: 1", r"Address: 5 ", r"Command: 53 "], "ir", 44444,
          forbid=WARN, note="half bit 44,444 cycles = 888.88 us (RC-5 888.89 us)"),
    Check("Sony SIRC IR transmitter (envelope, active low)", "test_census_ir_sirc", {"ir": sig("uo0")}, "ir_sirc",
          [r"Start", r"Command: 0x15", r"Address: 0x01", r"TV: Power"], "ir", 30000, forbid=WARN,
          note="2.4 ms header, 600 us unit, exact"),
    Check("RC-6 mode 0 IR transmitter (envelope, active low)", "test_census_ir_rc6", {"ir": sig("uo0")}, "ir_rc6",
          [r"Synchronisation", r"Startbit", r"Field: 0", r"Toggle: 1", r"Address: 00", r"Data: 0C"], "ir", 22222,
          forbid=WARN, note="t = 22,222 cycles = 444.44 us, double-width toggle bit"),
    Check("ISO 14443A modified Miller, reader to card (REQA, 93 20)", "test_census_miller", {"d": sig("uo0")},
          "miller", [r"^miller-1: 0011 0010 0 ?$", r"^miller-1: 0110 0100 1100 0001 0000 ?$"], "d", 472,
          forbid=WARN + [r"ERROR"], note="106 kbit/s: bit 472 cycles = 9.44 us, pause 2.5 us"),
    Check("PT2262 remote encoder, word 01f0ff1001f1", "test_census_rc_encode", {"d": sig("uo0")}, "rc_encode",
          [r"^rc_encode-1: 0$", r"^rc_encode-1: 1$", r"^rc_encode-1: f$", r"^rc_encode-1: 0$", r"^rc_encode-1: f$", r"^rc_encode-1: f$", r"^rc_encode-1: 1$", r"^rc_encode-1: 0$", r"^rc_encode-1: 0$", r"^rc_encode-1: 1$", r"^rc_encode-1: f$", r"^rc_encode-1: 1$",
           r"Sync"], "d", 2510, forbid=WARN + [r": U$"],
          note="alpha 50.2 us: short pulse 4 alpha, long 12 alpha, sync 4 + 124 alpha"),
    Check("Morse keyer, SOS at 1 ms per unit", "test_census_morse", {"d": sig("uo0")}, "morse:timeunit=0.001",
          [r"^morse-1: s$", r"^morse-1: o$", r"^morse-1: s$", r"^morse-1: sos$"], "d", 50000,
          forbid=WARN + [r"!!"], note="unit patched from 60 ms (20 WPM) to 1 ms (1,200 WPM) for simulation length"),
    Check("EM4100 tag emulator (field-clocked, RF/64)", "test_census_em4100", {"d": sig("uo0")}, "em4100",
          [r"Header", r"Version/customer: 1$", r"Version/customer: 2$", r"Data: 3$", r"Data: 4$", r"Data: A$",
           r"Data: B$", r"Data: C$", r"Data: D$", r"Data: 5$", r"Data: 6$", r"Stop bit",
           r"Column parity 1: OK", r"Column parity 4: OK", r"Tag: 1234ABCD56"], "d", 12800, forbid=WARN,
          note="bit = 64 field periods (512 us at 125 kHz), clocked by the modelled reader field"),
    Check("S/PDIF transmitter, 6 stereo frames", "test_census_spdif", {"d": sig("uo0")}, "spdif",
          [r"Audio 0xabcd00$", r"Audio 0x134500$", r"Audio 0x9cbe00$", r"Audio 0x145600$", r"Audio 0x8daf00$", r"Audio 0x156700$", r"Audio 0x7ea000$", r"Audio 0x167800$", r"Audio 0x6f9100$", r"Audio 0x178900$",
           r"Audio samplingrate:  32.55 kHz"], "d", 12, forbid=WARN + [r"Unknown"], corrupt_offset=0,
          note="UI 12 cycles = 240 ns, fs 32.552 kHz (+1.73 % from 32 kHz); sigrok syncs its clock on the first subframe"),
]


def run_segments(rows: List[Row]) -> List[List[Row]]:
    segs, cur = [], []
    for r in rows:
        if r.get("ui7", 0) == 0:
            cur.append(r)
        elif cur:
            segs.append(cur)
            cur = []
    if cur:
        segs.append(cur)
    return [s for s in segs if len(s) >= 16]


def write_vcd(path: Path, chans: Dict[str, List[int]]) -> None:
    names = list(chans)
    ids = [chr(33 + i) for i in range(len(names))]
    n = len(next(iter(chans.values())))
    with path.open("w") as f:
        f.write("$timescale 1 ns $end\n$scope module p $end\n")
        for nm, i in zip(names, ids):
            f.write(f"$var wire 1 {i} {nm} $end\n")
        f.write("$upscope $end\n$enddefinitions $end\n")
        prev = [None] * len(names)
        for t in range(n):
            ch = [f"{chans[nm][t]}{i}" for k, (nm, i) in enumerate(zip(names, ids)) if chans[nm][t] != prev[k]]
            if ch:
                f.write(f"#{t * CYCLE_NS}\n" + "\n".join(ch) + "\n")
            prev = [chans[nm][t] for nm in names]
        f.write(f"#{n * CYCLE_NS}\n")


def decode(check: Check, segs: List[List[Row]], corrupt: bool, sr: List[str]) -> List[str]:
    out: List[str] = []
    done_corrupt = False
    corrupt_chans = check.corrupt.split("+")
    f = check.signals[corrupt_chans[0]]
    target = max(range(len(segs)), key=lambda i: sum(
        1 for t in range(1, len(segs[i])) if f(segs[i][t]) != f(segs[i][t - 1])))
    with tempfile.TemporaryDirectory() as td:
        for k, seg in enumerate(segs):
            chans = {nm: [fn(r) for r in seg] for nm, fn in check.signals.items()}
            if corrupt and not done_corrupt and k == target:
                w = chans[corrupt_chans[0]]
                edges = [t for t in range(1, len(w)) if w[t] != w[t - 1]]
                if len(edges) >= 4:
                    t0 = edges[len(edges) // 2]
                    # invert one bit cell starting mid-transfer
                    off = check.bit // 2 if check.corrupt_offset is None else check.corrupt_offset
                    for t in range(t0 + off, min(len(w), t0 + off + check.bit)):
                        for ch in corrupt_chans:
                            chans[ch][t] ^= 1
                    done_corrupt = True
            p = Path(td) / f"seg{k}.vcd"
            write_vcd(p, chans)
            cmd = sr + ["-I", "vcd:downsample=20", "-i", str(p), "-P", check.decoder]
            if check.annotations:
                cmd += ["-A", check.annotations]
            res = subprocess.run(cmd, capture_output=True, text=True)
            out += [l for l in res.stdout.splitlines() if l.strip()]
    return out


def matches(lines: List[str], expect: List[str], forbid: List[str] = ()) -> bool:
    if any(re.search(f, l) for f in forbid for l in lines):
        return False
    i = 0
    for l in lines:
        if i < len(expect) and re.search(expect[i], l):
            i += 1
    return i == len(expect)


def main() -> int:
    cap_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "build" / "captures"
    sr = ["sigrok-cli"] if shutil.which("sigrok-cli") else ["nix", "shell", "nixpkgs#sigrok-cli", "-c", "sigrok-cli"]
    results = []
    for c in CHECKS:
        f = cap_dir / f"{c.capture}.vcd"
        if not f.exists():
            results.append((c, "no capture", "", ""))
            continue
        segs = run_segments(read_capture(f))
        good = decode(c, segs, False, sr)
        bad = decode(c, segs, True, sr)
        ok, neg = matches(good, c.expect, c.forbid), not matches(bad, c.expect, c.forbid)
        status = "PASS" if ok and neg else ("FAIL" if not ok else "WEAK (negative control still decodes)")
        results.append((c, status, good, bad))
    lines = ["# sigrok decodes of the RTL test captures", "",
             "| Check | Capture | sigrok decoder | Result | Note |", "|---|---|---|---|---|"]
    for c, status, good, _ in results:
        lines.append(f"| {c.name} | `{c.capture}` | `{c.decoder.split(':')[0]}` | {status} | {c.note} |")
    report = "\n".join(lines) + "\n"
    print(report)
    for c, status, good, bad in results:
        if status != "PASS":
            hi = lambda ls: [l for l in ls if not re.search(r": ([01JK]|SE[01])$", l)]
            print(f"--- {c.name}: {status}\n  decoded: {hi(good)[:40]}\n  corrupted: {hi(bad)[:20]}")
    return 0 if all(s == "PASS" for _, s, _, _ in results) else 1


if __name__ == "__main__":
    sys.exit(main())
