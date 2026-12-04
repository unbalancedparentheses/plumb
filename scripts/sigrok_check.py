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


# census fork C (single wire)
CHECKS += [
    Check("Stepper STEP/DIR, 5 up, 3 down, 2 up", "test_census_stepper_motor",
          {"step": sig("uo0"), "dir": sig("uo1")}, "stepper_motor:step=p.step:dir=p.dir",
          [r": 1 steps$", r": 2 steps$", r": 3 steps$", r": 4 steps$", r": 5 steps$", r": 4 steps$",
           r": 3 steps$", r": 2 steps$", r": 3 steps$"], "step", 500, corrupt_offset=500,
          note="10,000 steps/s, STEP high 5 us, DIR setup 5 us"),
    Check("4-bit Gray encoder, 20 up, 7 down, 3 up", "test_census_graycode",
          {f"d{k}": sig(f"uo{k}") for k in range(4)}, "graycode:d0=p.d0:d1=p.d1:d2=p.d2:d3=p.d3",
          [rf"^graycode-1: {n}$" for n in list(range(21)) + list(range(19, 12, -1)) + [14, 15]],
          "d0+d1", 1000, annotations="graycode=count:increment",
          forbid=[r"^graycode-1: ([+-][02-9]|\+-|±)"],
          note="one step per 20 us; every change is one line (the negative control flips two)"),
    Check("Wiegand 26-bit (H10301, FC 123, card 4567)", "test_census_wiegand",
          {"d0": sig("uio0"), "d1": sig("uio1")}, "wiegand:d0=p.d0:d1=p.d1:bitwidth_ms=1",
          [r"^wiegand-1: 26 bits 10111101100010001110101110$"], "d0", 2500, corrupt_offset=5000,
          annotations="wiegand=state", forbid=[r"invalid"],
          note="open collector, pulses 50 us, interval 500 us"),
    Check("PS/2 device: AA, host ED, FA, host 02, FA (open collector, host modelled)", "test_census_ps2",
          {"clk": sig("uio0"), "data": sig("uio1")}, "ps2:clk=p.clk:data=p.data",
          [r"Data: aa$", r"Parity OK", r"Data: ed$", r"Parity OK", r"Data: fa$", r"Parity OK",
           r"Data: 02$", r"Parity OK", r"Data: fa$", r"Parity OK"], "data", 4000,
          annotations="ps2=word:parity-ok:parity-err", forbid=[r"(?i)parity err"],
          note="device clock 12.5 kHz (40 us low / 40 us high); host-to-device bytes decoded too"),
    Check("AM2302/DHT22 host (open drain, sensor modelled)", "test_census_am230x", {"sda": sig("uio0")},
          "am230x:sda=p.sda", [r"Start", r"Response", r"Humidity: 65.2 %", r"Temperature: -10.1 °C",
                                r"Checksum: OK", r"End"], "sda", 1500,
          annotations="am230x=humidity:temperature:checksum:start:response:end", forbid=[r"not OK"],
          note="start signal 1.004 ms; bits sampled 40 us after the rising edge"),
    Check("TI SDQ master: reset, CC F0 10 00 written (open drain, bq2023 modelled)", "test_census_sdq",
          {"sdq": sig("uio0")}, "sdq:sdq=p.sdq:bitrate=14286",
          [r"Break", r"Byte: 0xcc$", r"Byte: 0xf0$", r"Byte: 0x10$", r"Byte: 0x00$"], "sdq", 3500,
          annotations="sdq=byte:break",
          note="sigrok sdq at 1/t(SLOT) = 14,286 bit/s decodes the master's writes; its pulse-width "
               "rule reads every read slot as 1, so the reads are checked by onewire_link below"),
    Check("TI SDQ master: reads (1-Wire compatible link)", "test_census_sdq", {"owr": sig("uio0")},
          "onewire_link:owr=p.owr,onewire_network",
          [r"Reset/presence: true", r": 0xcc ", r": 0xf0 ", r": 0x10 ", r": 0x00 ", r": 0x61 ",
           r": 0xa0 ", r": 0xa7 "], "owr", 3500, annotations="onewire_network",
          note="CRC-8 0x61 of F0 10 00, then memory bytes A0 A7; the network decoder restarts at "
               "each host readback, so its command names are not meaningful"),
    Check("SAE J1850 VPW transmitter, two frames", "test_census_j1850_vpw", {"data": sig("uo0")},
          "sae_j1850_vpw:data=p.data",
          [r"1x SOF", r": 68$", r": 6a$", r": f1$", r": 09$", r": 02$", r": 77$", r"EOF",
           r"1x SOF", r": 6c$", r": 10$", r": f1$", r": 22$", r": 11 5c$", r": b5$", r"EOF"], "data", 3200,
          annotations="sae_j1850_vpw=sof:ifs:prio:dest:src:mode:data:csum:warn",
          forbid=[r"(?i)unknown|short data|missing"],
          note="10.4 kbit/s: SOF 200 us, symbols 64/128 us exactly; CRC byte from the host"),
]


@dataclass
class SessionCheck(Check):
    """Decoded from a sigrok session file: sigrok-cli gives a decoder the samplerate of a VCD
    only after start(), and swim needs it there."""
    session_file: bool = True


CHECKS += [
    SessionCheck("STM8 SWIM host: entry, WOTF and ROTF of SWIM_CSR (open drain, STM8 modelled)",
                 "test_census_swim", {"swim": sig("uio0")}, "swim:swim=p.swim",
                 [r"enter sequence$", r"synchronization frame$", r"write on-the-fly$", r"byte count 0x01$",
                  r"address 0x007f80$", r": 0xa0$", r"read on-the-fly$", r"byte count 0x01$",
                  r"address 0x007f80$", r": 0xa0$"], "swim", 125,
                 annotations="swim=enterseq:cmd:cmd-unknown:bytes:address:data-write:data-read:ack:nack",
                 forbid=[r"nack$", r"unknown$"],
                 note="entry 4 x 999.78 us + 4 x 499.90 us; low-speed bits 2.76 us, 0 low 2.50 us, "
                      "1 low 0.26 us; the read byte is ACKed by the host"),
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
            if getattr(check, "session_file", False):
                # decoders that read the samplerate in start() (swim) only get it from a session file
                sp = p.with_suffix(".sr")
                subprocess.run(sr + ["-I", "vcd:downsample=20", "-i", str(p), "-o", str(sp)],
                               capture_output=True, check=True)
                cmd = sr + ["-i", str(sp), "-P", check.decoder]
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
