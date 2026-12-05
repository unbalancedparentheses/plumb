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
    # decode the run stretches as one capture: for a clocked bus whose clock is stopped (held by a
    # pull) while the host pauses the lanes, the pause only stretches a clock phase
    join: bool = False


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
    Check("MIDI OUT, four channel messages", "test_census_midi", {"rx": sig("uo0")},
          "uart:rx=p.rx:baudrate=31250,midi",
          [r"Channel 1: note on \(note = 60 'C4', velocity = 100\)", r"Channel 1: note off \(note = 60",
           r"Channel 1: control change 'channel volume MSB.*param = 0x7f", r"Channel 6: program change"],
          "rx", 1600, annotations="midi", forbid=WARN, note="31,250 baud exactly (1600 cycles/bit)"),
    Check("LIN 2.x master, two frames", "test_census_lin", {"rx": sig("uo0")},
          "uart:rx=p.rx:baudrate=19200,lin",
          [r"Break condition", r"^lin-1: Sync$", r"ID: 10 Parity: 1 \(ok\)", r"Data: 0x12", r"Data: 0x34",
           r"Data: 0xAB", r"Data: 0xFF", r"Checksum: 0xBD", r"Break condition", r"^lin-1: Sync$",
           r"ID: 23 Parity: 2 \(ok\)", r"Data: 0x80", r"Checksum: 0xDB"],
          "rx", 2604, annotations="lin", forbid=WARN + [r"(?i)bad|!="],
          note="19,201 baud (2604 cycles/bit), break 13 Tbit, enhanced checksum computed by the firmware"),
    Check("Modbus RTU master, two frames", "test_census_modbus_rtu", {"tx": sig("uo0")},
          "uart:tx=p.tx:baudrate=19200:parity=even,modbus",
          [r"Slave ID: 17", r"Function 3: Read Holding Registers", r"Start at address 0x6B", r"Read 3 units",
           r"CRC correct", r"Slave ID: 1$", r"Function 6: Write Single Register", r"Address 0x1 ",
           r"Register Value 0x3 ", r"CRC correct"],
          "tx", 2604, annotations="modbus", forbid=WARN,
          note="8E1 at 19,201 baud, CRC-16 computed by the firmware with the codec"),
    Check("Futaba S.BUS frame, 16 channels + failsafe", "test_census_sbus", {"rx": sig("uo0")},
          "uart:rx=p.rx:baudrate=100000:parity=even:stop_bits=2.0:invert_rx=yes,sbus_futaba",
          [r"^sbus_futaba-1: 0x0f$"] + [rf"^sbus_futaba-1: {v}$" for v in
           (172, 992, 1811, 0, 2047, 1024, 1, 1500, 300, 600, 900, 1200, 1400, 1600, 1800, 2000, 0, 0, 0, 1)]
          + [r"^sbus_futaba-1: 0x00$"], "rx", 500, annotations="sbus_futaba", forbid=WARN,
          note="inverted 8E2 at 100 kbaud exactly, parity computed by the firmware"),
    Check("AVR PDI: STCS x2, LDCS x2 with device replies", "test_census_avr_pdi",
          {"reset": sig("uio1"), "data": sig("uio0")}, "avr_pdi:reset=p.reset:data=p.data",
          [r"STCS ctrl 0x03", r"STCS reset 0x59", r"LDCS reset 0x01", r"LDCS ctrl 0x03"],
          "data", 50, annotations="avr_pdi", forbid=WARN + [r"(?i)parity error|frame"],
          note="PDI_CLK ~1 MHz (50..62-cycle cells), parity computed by the firmware; device replies decoded too"),
    Check("T5577 downlink: standard write to block 1", "test_census_t55xx", {"data": sig("uo0")},
          "t55xx:data=p.data", [r"Start gap", r"Opcode: 10$", r"Lock: 0$", r"Data: 148040$", r"Addr: 1$"],
          "data", 9600, annotations="t55xx", forbid=WARN, corrupt_offset=0,
          note="125 kHz carrier (400 cycles), start gap 40 Tc, write gaps 24.5 Tc, 0/1 = 23.5/55.5 Tc of field"),
]

# census fork A (sync serial)
CHECKS += [
    Check("Microwire host, 93C46 x16: EWEN, WRITE, status poll, READ", "test_census_microwire",
          {"cs": sig("uio0"), "sk": sig("uio1"), "si": sig("uio2"), "so": sig("uio3")},
          "microwire:cs=p.cs:sk=p.sk:si=p.si:so=p.so,eeprom93xx:addresssize=6:wordsize=16",
          [r"Write enable", r"Write word", r"Address: 0x0005", r"Data: 0xbeef", r"Busy", r"Ready",
           r"Read word", r"Address: 0x0005", r"Data: 0xbeef"], "si", 50,
          annotations="microwire=status-check-ready:status-check-busy:warning,eeprom93xx",
          forbid=[r"(?i)not enough|not high|start bit low|clock high|sk high|warning"],
          note="SK 1 MHz (50 cycles, 500 ns high / 500 ns low)"),
    Check("MDIO clause 22 STA: write, two reads (PHY modelled)", "test_census_mdio",
          {"mdc": sig("uio1"), "mdio": sig("uio0")}, "mdio:mdc=p.mdc:mdio=p.mdio",
          [r"WRITE: BEEF PHYAD: 01 REGAD: 04$", r"READ:  BEEF PHYAD: 01 REGAD: 04$",
           r"READ:  0141 PHYAD: 01 REGAD: 02$"], "mdio", 20, annotations="mdio=decode:frame-error",
          forbid=[r"(?i)error|invalid|short|illegal"],
          note="MDC 2.5 MHz (20 cycles), 32-bit preamble, PHY drives read data 300 ns after MDC rises"),
    Check("NES console reads a standard controller (CD4021 modelled)", "test_census_nes_gamepad",
          {"clk": sig("uio1"), "miso": sig("uio2")}, "spi:clk=p.clk:miso=p.miso:cpol=1:cpha=0,nes_gamepad",
          [r"^nes_gamepad-1: A \+ Start$", r"^nes_gamepad-1: North \+ West$",
           r"^nes_gamepad-1: No button is pressed$"], "miso", 600, annotations="nes_gamepad",
          forbid=[r"(?i)not connected"], note="LATCH 12 us, CLK 6 us low / 6 us high, 8 pulses"),
    Check("TLC5620 DAC: four register writes, then LDAC", "test_census_tlc5620",
          {"clk": sig("uio0"), "data": sig("uio1"), "load": sig("uio2"), "ldac": sig("uio3")},
          "tlc5620:clk=p.clk:data=p.data:load=p.load:ldac=p.ldac",
          [r"DAC value: 128$", r"Setting DACA register value to 1.65V", r"DAC value: 64$",
           r"Setting DACB register value to 1.65V", r"DAC value: 255$", r"Setting DACC register value to 3.29V",
           r"DAC value: 1$", r"Setting DACD register value to 0.03V",
           r"Updating voltages: DACA=1.65V DACB=1.65V DACC=3.29V DACD=0.03V"], "data", 50,
          annotations="tlc5620=value:reg-write:voltage-update:voltage-update-all:invalid-cmd",
          forbid=[r"(?i)too short|invalid"], note="CLK 1 MHz (50 cycles), LOAD and LDAC pulses 500 ns"),
    Check("ST7735 TFT: COLMOD, CASET, RASET, RAMWR 4 pixels, DISPON", "test_census_st7735",
          {"cs": sig("uio0"), "clk": sig("uio1"), "mosi": sig("uio2"), "dc": sig("uio3")},
          "st7735:cs=p.cs:clk=p.clk:mosi=p.mosi:dc=p.dc",
          [r"^st7735-1: 3A$", r"^st7735-1: 05$", r"^st7735-1: 2A$", r"^st7735-1: COLMOD: Interface pixel format$",
           r"^st7735-1: 00$", r"^st7735-1: 0A$", r"^st7735-1: 00$", r"^st7735-1: 0B$",
           r"^st7735-1: 2B$", r"^st7735-1: CASET: Column address set$", r"^st7735-1: 00$", r"^st7735-1: 14$",
           r"^st7735-1: 00$", r"^st7735-1: 15$", r"^st7735-1: 2C$", r"^st7735-1: RASET: Row address set$",
           r"^st7735-1: F8$", r"^st7735-1: 00$", r"^st7735-1: 07$", r"^st7735-1: E0$",
           r"^st7735-1: 00$", r"^st7735-1: 1F$", r"^st7735-1: FF$", r"^st7735-1: FF$",
           r"^st7735-1: 29$", r"^st7735-1: RAMWR: Memory write$", r"^st7735-1: 00$", r"^st7735-1: DISPON: Display on$"],
          "mosi", 4, annotations="st7735=command:data:description",
          forbid=[r"(?i)unknown"], note="SCL 12.5 MHz (4 cycles per bit), D/CX per byte"),    Check("JTAG host: TAP reset, IR = IDCODE, 32-bit IDCODE read (TAP modelled)", "test_census_jtag",
          {"tck": sig("uio0"), "tms": sig("uio1"), "tdi": sig("uio2"), "tdo": sig("uio3")},
          "jtag:tck=p.tck:tms=p.tms:tdi=p.tdi:tdo=p.tdo",
          [r"IR TDI: 1110 \(0xe\), 4 bits", r"IR TDO: 0001 \(0x1\), 4 bits", r"DR TDO: .*\(0x77\), 8 bits",
           r"DR TDO: .*\(0x477\), 16 bits", r"DR TDO: .*\(0xa00477\), 24 bits",
           r"DR TDO: .*\(0x4ba00477\), 32 bits"], "tms", 10,
          annotations="jtag=bitstring-tdi:bitstring-tdo",
          note="TCK 5 MHz (10 cycles); IDCODE read 8 bits per DR scan, each scan Idle to Idle"),    Check("3-wire SPI mode 3 (one SDIO line): read ID, write 2 registers, 2-byte read", "test_census_spi3w",
          {"cs": sig("uio0"), "clk": sig("uio1"), "sdio": sig("uio2")},
          "spi:cs=p.cs:clk=p.clk:mosi=p.sdio:cpol=1:cpha=1",
          [r"^spi-1: D0$", r"^spi-1: 58$", r"^spi-1: 74$", r"^spi-1: 27$", r"^spi-1: 75$", r"^spi-1: A0$",
           r"^spi-1: F4$", r"^spi-1: 27$", r"^spi-1: A0$"], "sdio", 10, annotations="spi=mosi-data",
          note="SCK 5 MHz (10 cycles); SDIO carries both directions, decoded as one data line"),
    Check("RC servo PWM, channel 0 (1.0 ms pulse, 50 Hz)", "test_census_servo_pwm", {"d": sig("uo0")},
          "pwm:data=p.d", [r"^pwm-1: 5\.000000%$", r"^pwm-1: 20\.0 ms$"], "d", 25_000, corrupt_offset=0,
          annotations="pwm=duty-cycle:period",
          note="frame 20.000 ms (1,000,000 cycles); width 1.000 ms + 4 us x v"),
    Check("RC servo PWM, channel 2 (2.0 ms pulse, 50 Hz)", "test_census_servo_pwm", {"d": sig("uo2")},
          "pwm:data=p.d", [r"^pwm-1: 10\.000000%$", r"^pwm-1: 20\.0 ms$"], "d", 25_000, corrupt_offset=0,
          annotations="pwm=duty-cycle:period"),
    Check("SLE 4442 card: reset + ATR, READ MAIN MEMORY at FC, outgoing data", "test_census_sle4442",
          {"rst": sig("uio0"), "clk": sig("uio1"), "io": sig("uio2")}, "sle44xx:rst=p.rst:clk=p.clk:io=p.io",
          [r"^sle44xx-1: Answer To Reset: a2 13 10 91$", r"^sle44xx-1: read main memory, addr fc$",
           r"^sle44xx-1: Outgoing: de ad be ef$"], "io", 1027,
          annotations="sle44xx=atr_data:cmd_data:out_data",
          note="CLK 48.7 kHz (1,027 cycles per bit, high 10.26 us); START/STOP 5.14 us inside CLK high"),
    Check("SEGA Maple bus: two host frames (device request, get condition)", "test_census_maple_bus",
          {"a": sig("uio0"), "b": sig("uio1")}, "maple_bus:sdcka=p.a:sdckb=p.b",
          [r"^maple_bus-1: Size: 00$", r"^maple_bus-1: DstAP: 20$", r"^maple_bus-1: Cmd: 01$",
           r"^maple_bus-1: Cksum: 21$", r"^maple_bus-1: Size: 01$", r"^maple_bus-1: Cmd: 09$",
           r"^maple_bus-1: Data: 01$", r"^maple_bus-1: Cksum: 29$"], "b", 25,
          annotations="maple_bus=fields:warnings",
          note="2 Mbit/s inside a byte (25 cycles per bit), pattern edges 250 ns apart"),
    Check("CAN FD with bit-rate switch, 500 kbit/s / 2 Mbit/s (receiver modelled)", "test_census_canfd",
          {"can": sig("uio0")}, "can:can_rx=p.can:nominal_bitrate=500000:fast_bitrate=2000000:sample_point=80",
          [r"Identifier: 291 \(0x123\)", r"Flexible data format: 1", r"Bit rate switch: 1",
           r"Data length code: 8", r"Data byte 0: 0x11", r"Data byte 6: 0xff", r"Data byte 7: 0x00",
           r"CRC-17 sequence", r"CRC delimiter: 1", r"ACK slot: ACK", r"End of frame",
           r"Identifier: 165 \(0xa5\)", r"Bit rate switch: 1", r"Data length code: 2", r"Data byte 0: 0xc3",
           r"CRC-17 sequence", r"CRC delimiter: 1", r"ACK slot: ACK", r"End of frame"], "can", 25,
          forbid=[r"(?i)must be|mismatch|not long enough|invalid"],  # "Error state indicator" is ESI
          note="nominal 100 cycles, data 25 cycles, BRS 85, CRC delimiter 40 (sample point 80 %); "
               "sigrok does not check the CRC"),
    Check("FlexRay 10 Mbit/s: two static frames (8 and 2 payload bytes)", "test_census_flexray",
          {"ch": sig("uo0")}, "flexray:channel=p.ch:bitrate=10000000",
          [r"Transmission start sequence", r"Null frame indicator: data frame", r"Frame ID: 5$",
           r"Payload length: 4$", r"Header CRC: 0x4DA \(OK\)", r"Cycle: 3$", r"Data byte 0: 0x01",
           r"Data byte 7: 0x80", r"Frame CRC: 0xC077D5 \(OK\)", r"Frame end sequence", r"Channel idle delimiter",
           r"Frame ID: 33$", r"Payload length: 1$", r"Header CRC: 0x2A4 \(OK\)", r"Data byte 0: 0xa5",
           r"Data byte 1: 0x5a", r"Frame CRC: 0x8FCABF \(OK\)", r"Frame end sequence"], "ch", 5,
          annotations="flexray=fields:warnings", forbid=[r"\(bad\)", r"Collision avoidance"],
          note="5 cycles per bit, TSS 15 bits, BSS per byte; sigrok checks the header and frame CRCs"),
]

# census fork B (audio/clocked)
I2S_WORDS = [("Left", "00001234"), ("Right", "0000abcd"), ("Left", "00008001"), ("Right", "00007ffe"),
             ("Left", "000000ff"), ("Right", "0000ff00"), ("Left", "00005555"), ("Right", "0000aaaa"),
             ("Left", "0000ffff"), ("Right", "00000000"), ("Left", "00000f0f"), ("Right", "0000c3c3")]
CHECKS += [
    Check("I2S transmitter, 16-bit stereo, six frames", "test_census_i2s",
          {"sck": sig("uo0"), "ws": sig("uo1"), "sd": sig("uo2")}, "i2s:sck=p.sck:ws=p.ws:sd=p.sd",
          [rf"^i2s-1: {c} channel: {v}$" for c, v in I2S_WORDS], "sd", 35,
          forbid=[r"(?i)received|expected|error"],
          note="SCK 35 cycles (1.4286 MHz), fs 44,642.86 Hz (+1.23 % from 44.1 kHz)"),
]

TDM_SLOTS = ["1234", "5678", "9abc", "def0", "8000", "0001", "ffff", "0000",
             "a5a5", "5a5a", "00ff", "ff00", "1111", "2222", "4444", "8888"]
CHECKS += [
    Check("TDM4 audio transmitter, four frames", "test_census_tdm_audio",
          {"clk": sig("uo0"), "fs": sig("uo1"), "d": sig("uo2")},
          "tdm_audio:clock=p.clk:frame=p.fs:data=p.d:channels=4",
          [rf"^tdm_audio-1: Channel {k % 4 + 1}: {v}$" for k, v in enumerate(TDM_SLOTS)], "d", 16,
          note="BCLK 16 cycles (3.125 MHz), 4 x 16-bit slots, fs 48,828 Hz (+1.73 % from 48 kHz)"),
]

# sigrok's xy2-100 closes a bit on the next rising clock edge, so the last frame before the clock
# stops is not decoded; the test's own receiver checks all five.
def _xy2(axis, pin, vals):
    exp = [r for v in vals for r in (r"16 bit Position Frame", r"^xy2-100-1: OK$", rf"^xy2-100-1: {v}$")]
    return Check(f"XY2-100 transmitter, {axis} axis, 16-bit position frames", "test_census_xy2_100",
                 {"clk": sig("uo0"), "sync": sig("uo1"), "data": sig(pin)},
                 "xy2-100:clk=p.clk:sync=p.sync:data=p.data", exp, "data", 25,
                 forbid=[r"(?i)error|parity|not enough|NOK|careful"],
                 note="CLOCK 25 cycles = 2.000 MHz, 100 kHz frames, parity computed on chip")


CHECKS += [_xy2("X", "uo2", [0, -32768, 4660, -21846]), _xy2("Y", "uo3", [-1, 32767, -292, 21845])]

CHECKS += [
    Check("Digital caliper output, three frames", "test_census_caliper",
          {"clk": sig("uo0"), "data": sig("uo1")}, "caliper:clk=p.clk:data=p.data",
          [r"^caliper-1: 12\.34mm$", r"^caliper-1: -5\.67mm$", r"^caliper-1: 1\.2345in$"], "data", 650,
          forbid=[r"(?i)timeout"], corrupt_offset=0, note="13 us bits (650 cycles), 24-bit frames, mm and inch"),
]

GB_SPI = "spi:clk=p.clk:mosi=p.mosi:miso=p.miso:cpol=1:cpha=1"
GB_SIGS = {"clk": sig("uo0"), "mosi": sig("uo1"), "miso": sig("ui0")}
CHECKS += [
    Check("Game Boy link (SPI mode 3, 8192 Hz), chip SO", "test_census_gameboy_link", GB_SIGS, GB_SPI,
          [r"^spi-1: 01$", r"^spi-1: 55$", r"^spi-1: C3$"], "mosi", 6104, annotations="spi=mosi-data",
          note="SC 6104 cycles = 8191.35 Hz (-0.008 %), no CS"),
    Check("Game Boy link (SPI mode 3, 8192 Hz), partner SI", "test_census_gameboy_link", GB_SIGS, GB_SPI,
          [r"^spi-1: 02$", r"^spi-1: AA$", r"^spi-1: 3C$"], "miso", 6104, annotations="spi=miso-data"),
]

CHECKS += [
    Check("SD card CMD line at 400 kHz: CMD0, CMD8 -> R7 twice", "test_census_sd_cmd",
          {"cmd": sig("uio0"), "clk": sig("uio1")}, "sdcard_sd:cmd=p.cmd:clk=p.clk",
          [r"Command: GO_IDLE_STATE \(0\)", r"CRC: 0x4a$", r"Command: SEND_IF_COND \(8\)",
           r"Argument: 0x000001aa$", r"CRC: 0x43$", r"Transmission: card", r"Argument: 0x000001aa$",
           r"Response: R7", r"Voltage accepted: 2.7-3.6V", r"Transmission: host", r"Argument: 0x0000015a$",
           r"CRC: 0x4d$", r"Transmission: card", r"Argument: 0x0000015a$", r"Response: R7",
           r"Transmission: host", r"Argument: 0x000001aa$", r"CRC: 0x42$"], "cmd", 125, join=True,
          forbid=[r"(?i)error|mismatch|unknown"],
          note="CLK 125 cycles = 400 kHz; card modelled; stretches where the host reads a byte joined"),
]

CHECKS += [
    Check("Oregon Scientific v3 OOK, THWR800 temperature message", "test_census_oregon",
          {"d": sig("uo0")}, "ook:data=p.d,ook_oregon",
          [r"^ook_oregon-1: Oregon v3 Preamble$", r"^ook_oregon-1: SensorID: c844$", r"^ook_oregon-1: Ch: 1$",
           r"^ook_oregon-1: THWR800 - Temp$", r"^ook_oregon-1: \+21\.7℃$",
           r"^ook_oregon-1: Checksum OK Calc 37 Rx 37"], "d", 48828,
          forbid=[r"(?i)error|not oregon|too short"], corrupt_offset=0,
          note="Manchester 1024 bit/s (48,828-cycle cells), 24-bit preamble, v3 checksum by the host"),
]

CHECKS += [
    Check("cJTAG (IEEE 1149.7): escape, activation, OScan1 IDCODE read", "test_census_cjtag",
          {"tckc": sig("uio0"), "tmsc": sig("uio1")}, "cjtag:tckc=p.tckc:tmsc=p.tmsc",
          [r"^cjtag-1: CJTAG_OAC$", r"^cjtag-1: CJTAG_EC$", r"^cjtag-1: CJTAG_CP$", r"^cjtag-1: OSCAN1$",
           r"^cjtag-1: DR TDI: 1{32} \(0xffffffff\), 32 bits$",
           r"^cjtag-1: DR TDO: 00011110010110100001101100110111 \(0x1e5a1b37\), 32 bits$",
           r"^cjtag-1: UPDATE-DR$"], "tmsc", 10, join=True,
          note="TCKC 10 cycles = 5 MHz, 3 TCKC per TCK in OScan1; target modelled; TCKC stopped low "
               "where the host reads a byte (joined)"),
]

# Differential bi-phase survives an inverted window that starts on an edge, and sigrok's qi
# resynchronises on any 1111 0, so the negative control inverts from the middle of the second
# packet's first header bit (275,010 cycles after the capture's middle edge) to the middle of the
# next bit, which flips both.
CHECKS += [
    Check("Qi (WPC) receiver packets: Signal Strength, Control Error", "test_census_qi",
          {"qi": sig("uo0")}, "qi:qi=p.qi",
          [r"^qi-1: 01$", r"^qi-1: 80$", r"^qi-1: 81$", r"^qi-1: Signal Strength: 128$", r"^qi-1: Checksum OK$",
           r"^qi-1: 03$", r"^qi-1: fb$", r"^qi-1: f8$", r"^qi-1: Control Error: -5$", r"^qi-1: Checksum OK$"],
          "qi", 25000, corrupt_offset=275_010, forbid=[r"(?i)(start|parity|stop|checksum) err"],
          note="2 kbit/s differential bi-phase (25,000-cycle bits, +/- 5 cycles), parity computed on chip"),
]

# A gap is a stretch without carrier edges, and inverting it leaves it one, so the negative control
# starts its inverted window in the middle of a write gap of the second command (34,900 cycles after
# the capture's middle edge), splitting it.
CHECKS += [
    Check("EM4305 reader downlink: Login, Write Word", "test_census_em4305",
          {"d": sig("uo0")}, "em4305:data=p.d",
          [r"^em4305-1: First field stop$", r"^em4305-1: Login$", r"^em4305-1: Data: 78$", r"^em4305-1: Data: 56$",
           r"^em4305-1: Data: 34$", r"^em4305-1: Data: 12$", r"^em4305-1: Column parity OK$",
           r"^em4305-1: Login password: 12345678$", r"^em4305-1: First field stop$", r"^em4305-1: Write word$",
           r"^em4305-1: Addr: 1$", r"^em4305-1: Data: 1$", r"^em4305-1: Data: 5A$", r"^em4305-1: Data: FE$",
           r"^em4305-1: Data: CA$", r"^em4305-1: Column parity OK$", r"^em4305-1: Stop bit$"],
          "d", 12800, corrupt_offset=34_900, forbid=[r"(?i)fail|error"],
          note="125 kHz field (400 cycles), 32-FC bits, 0 = 16 FC field + 16 FC gap, 60-FC first field stop"),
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
    if check.join:
        segs = [[r for s in segs for r in s]]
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
        stack = "+".join(d.split(":")[0] for d in c.decoder.split(","))
        lines.append(f"| {c.name} | `{c.capture}` | `{stack}` | {status} | {c.note} |")
    report = "\n".join(lines) + "\n"
    print(report)
    for c, status, good, bad in results:
        if status != "PASS":
            hi = lambda ls: [l for l in ls if not re.search(r": ([01JK]|SE[01])$", l)]
            print(f"--- {c.name}: {status}\n  decoded: {hi(good)[:40]}\n  corrupted: {hi(bad)[:20]}")
    return 0 if all(s == "PASS" for _, s, _, _ in results) else 1


if __name__ == "__main__":
    sys.exit(main())
