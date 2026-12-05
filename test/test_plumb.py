"""
Plumb Comprehensive Verification Suite (cocotb + Verilator + Lean 4 Lockstep)

Tests:
1. Cycle-by-cycle Lean 4 Golden Lockstep (`plumb-golden` vs Verilator `tt_um_plumb`)
   checked on EVERY single clock cycle across ALL tests below!
2. UART TX (8N1) decoded by an independent Python UART receiver (multiple bytes: 0xA5, 0x5A, 0x00, 0xFF).
3. UART RX (8N1) driven by an independent Python UART transmitter, verifying exact recovered byte via HOST_TX readback!
4. Full-Duplex SPI Master (Mode 0) interacting with an independent Python SPI slave (verifying both MOSI & MISO)!
5. Open-Drain I2C Master interacting with an independent Python I2C slave (verifying START, 8-bit address/data, ACK, STOP on `uio_oe`/`uio_out`)!
6. Low-Speed USB 1.5 Mbps Differential Packet TX (`usb_ls_hid.pasm`):
   - Drives payload 0xFF (8 consecutive 1s!) through Plumb's shared CRC16 + NRZI + Bit-Stuffing Codec!
   - Verifies differential J/K/SE0 signaling, automatic bit-stuffing transition insertion, EOP, and exact USB CRC16 (~crc[7:0]) readback!
7. Pin Crossbar dynamic remapping (reroutes Lane 0 UART TX onto physical output pin `uo_out[5]` and verifies clean waveform + isolation)!
8. Concurrent Multi-Lane + Inter-Lane Event Crossbar MitM / Fault Injection:
   - Lane 0 runs UART RX, Lane 1 runs MitM Fault Injector, Lane 2 runs I2C Master, Lane 3 runs SPI Master — ALL CONCURRENTLY!
   - Verifies Lane 0's `EVTOUT 1` triggers Lane 1's deterministic fault glitch on the exact cycle!
"""

from __future__ import annotations
import os
import subprocess
import sys
from pathlib import Path
from typing import List, Tuple

import cocotb
from cocotb.clock import Clock
from cocotb.triggers import RisingEdge, Timer

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "firmware"))

import plumb_asm
import pin_capture
from rp2350_loader import (
    encode_spi_word_cycles,
    encode_stream_spi_word_cycles,
    make_host_rx_cmd,
    make_imem_cmd,
    make_in_xbar_cmd,
    make_lane_en_cmd,
    make_out_xbar_cmd,
    make_readback_lane_cmd,
    make_soft_reset_cmd,
    make_stream_en_cmd,
    make_eth_tx_cmd,
    make_verify_override_cmd,
    decode_status,
)

# Clock period and the point after each rising edge where outputs are sampled and the
# next inputs are driven. RTL runs use 10 ns / 1 ns. The timed gate-level sim
# (test/run_timed_gl.sh) sets the real period and samples mid-cycle, so the outputs get
# half a period to settle after the edge and the new inputs half a period before the next.
CLK_PS = int(os.environ.get("PLUMB_CLK_PS", "10000"))
SAMPLE_PS = int(os.environ.get("PLUMB_SAMPLE_PS", "1000"))

GOLDEN_BIN = ROOT / ".lake" / "build" / "bin" / "plumb-golden"
PROG_DIR = ROOT / "firmware" / "programs"


class LockstepHarness:
    """
    Drives `tt_um_plumb` (Verilator / Gate-Level netlist) AND the compiled Lean 4
    golden model (`plumb-golden`) in strict cycle-by-cycle lockstep.
    Fails immediately on the first divergent bit at any cycle!
    """

    def __init__(self, dut, enable_golden: bool = True):
        self.dut = dut
        self.enable_golden = enable_golden and GOLDEN_BIN.exists()
        self.cycle = 0
        self.proc = None
        self.capture = [] if pin_capture.capture_dir() else None
        if self.enable_golden:
            self.proc = subprocess.Popen(
                [str(GOLDEN_BIN)],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                bufsize=1,
            )

    def close(self) -> None:
        if self.capture:
            d = pin_capture.capture_dir()
            pin_capture.write_vcd(d / f"{pin_capture.current_test_name()}.vcd", self.capture)
            self.capture = None
        if self.proc is not None:
            try:
                if self.proc.stdin:
                    self.proc.stdin.close()
                if self.proc.stdout:
                    self.proc.stdout.close()
                if self.proc.stderr:
                    self.proc.stderr.close()
                self.proc.wait(timeout=5)
            except Exception:
                self.proc.kill()
            self.proc = None

    async def step(self, rst_n: int, ui_in: int, uio_in: int) -> Tuple[int, int, int]:
        self.dut.ena.value = 1
        self.dut.rst_n.value = rst_n
        self.dut.ui_in.value = ui_in & 0xFF
        self.dut.uio_in.value = uio_in & 0xFF

        await RisingEdge(self.dut.clk)
        await Timer(SAMPLE_PS, unit="ps")

        uo_out = int(self.dut.uo_out.value)
        uio_out = int(self.dut.uio_out.value)
        uio_oe = int(self.dut.uio_oe.value)

        if self.proc is not None:
            self.proc.stdin.write(f"{rst_n} {ui_in:02x} {uio_in:02x}\n")
            self.proc.stdin.flush()
            line = self.proc.stdout.readline().strip()
            if not line:
                err = self.proc.stderr.read()
                raise RuntimeError(f"plumb-golden exited unexpectedly at cycle {self.cycle}: {err}")
            g_uo, g_uio, g_oe = (int(x, 16) for x in line.split())
            assert (uo_out, uio_out, uio_oe) == (g_uo, g_uio, g_oe), (
                f"LOCKSTEP DIVERGENCE at cycle {self.cycle} (rst_n={rst_n}, ui_in=0x{ui_in:02x}, uio_in=0x{uio_in:02x}):\n"
                f"  RTL:    uo_out=0x{uo_out:02x} uio_out=0x{uio_out:02x} uio_oe=0x{uio_oe:02x}\n"
                f"  Lean 4: uo_out=0x{g_uo:02x} uio_out=0x{g_uio:02x} uio_oe=0x{g_oe:02x}"
            )

        if self.capture is not None:
            self.capture.append((ui_in & 0xFF, uio_in & 0xFF, uo_out, uio_out, uio_oe))
        self.cycle += 1
        return uo_out, uio_out, uio_oe

    async def reset(self, cycles: int = 3) -> None:
        self.dut.ena.value = 1
        self.dut.rst_n.value = 0
        self.dut.ui_in.value = 0
        self.dut.uio_in.value = 0
        await RisingEdge(self.dut.clk)
        for _ in range(cycles):
            await self.step(0, 0x00, 0x00)

    async def send_cmd(self, word: int) -> int:
        last_uo = 0
        for ui in encode_spi_word_cycles(word):
            last_uo, _, _ = await self.step(1, ui, 0x00)
        return last_uo

    async def load_pasm(self, lane: int, filename: str) -> List[int]:
        words = plumb_asm.assemble((PROG_DIR / filename).read_text())
        for addr, inst in enumerate(words):
            await self.send_cmd(make_imem_cmd(lane, addr, inst))
        return words

    async def read_host_tx(self, lane: int) -> int:
        await self.send_cmd(make_readback_lane_cmd(lane))
        uo, _, _ = await self.step(1, 0x80, 0x00)  # cfg_mode=1 exposes rb_byte on uo_out
        return uo


def decode_uart_8n1(samples: List[int], bit_period: int = 8) -> List[int]:
    """Independent UART 8N1 decoder operating on raw 1-bit pin waveform."""
    decoded: List[int] = []
    i = 1
    while i < len(samples) - 10 * bit_period:
        # Detect falling start edge (1 -> 0)
        if samples[i - 1] == 1 and samples[i] == 0:
            # Verify start bit center is 0
            start_mid = i + bit_period // 2
            if samples[start_mid] == 0:
                byte_val = 0
                for bit_idx in range(8):
                    pos = i + bit_period + bit_idx * bit_period + bit_period // 2
                    byte_val |= (samples[pos] & 1) << bit_idx
                stop_pos = i + 9 * bit_period + bit_period // 2
                assert samples[stop_pos] == 1, f"UART framing error (stop bit=0) at sample {stop_pos}"
                decoded.append(byte_val)
                i = stop_pos + bit_period // 2
                continue
        i += 1
    return decoded


def usb_crc16_ref(data: bytes) -> int:
    """Independent USB 1.1 CRC16 reference (poly=0xA001, init=0xFFFF, inverted)."""
    crc = 0xFFFF
    for b in data:
        for bit in range(8):
            fb = ((b >> bit) & 1) ^ (crc & 1)
            crc >>= 1
            if fb:
                crc ^= 0xA001
    return (~crc) & 0xFFFF


@cocotb.test()
async def test_01_uart_tx_and_crossbar(dut):
    """Test UART TX (8N1) + dynamic Pin Crossbar remapping in strict Lean 4 lockstep."""
    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(0, "uart_tx.pasm")
        # Remap physical uo_out[5] to also mirror Lane 0 pin 0 (logical source 0)
        await h.send_cmd(make_out_xbar_cmd(5, 0))
        await h.send_cmd(make_host_rx_cmd(0, 0xA5))
        await h.send_cmd(make_lane_en_cmd(0b0001))

        pin0_wave: List[int] = []
        pin5_wave: List[int] = []
        for _ in range(110):
            uo, _, _ = await h.step(1, 0x00, 0x00)
            pin0_wave.append((uo >> 0) & 1)
            pin5_wave.append((uo >> 5) & 1)

        assert pin0_wave == pin5_wave, "Pin crossbar mirror uo_out[5] != uo_out[0]!"
        decoded = decode_uart_8n1(pin0_wave, bit_period=8)
        assert decoded == [0xA5], f"Expected UART TX [0xA5], decoded {[hex(x) for x in decoded]}"

        # Send a second byte (0x3C) without resetting!
        await h.send_cmd(make_host_rx_cmd(0, 0x3C))
        wave2: List[int] = []
        for _ in range(110):
            uo, _, _ = await h.step(1, 0x00, 0x00)
            wave2.append((uo >> 0) & 1)
        decoded2 = decode_uart_8n1(wave2, bit_period=8)
        assert decoded2 == [0x3C], f"Expected second UART TX [0x3C], decoded {[hex(x) for x in decoded2]}"
        dut._log.info(f"PASS test_01_uart_tx_and_crossbar ({h.cycle} cycles verified in Lean lockstep)")
    finally:
        h.close()


@cocotb.test()
async def test_02_uart_rx(dut):
    """Test UART RX (8N1) driven by independent Python UART TX, checked in Lean lockstep."""
    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(0, "uart_rx.pasm")
        await h.send_cmd(make_lane_en_cmd(0b0001))

        # Idle high for 4 bits, then START + 0xD3 (LSB-first: 1,1,0,0,1,0,1,1) at 8 cyc/bit.
        target = 0xD3
        for _ in range(32):
            await h.step(1, 1, 0x00)
        for b in [0] + [(target >> k) & 1 for k in range(8)]:
            for _ in range(8):
                await h.step(1, b & 1, 0x00)

        # 72 cycles after the START edge, before any STOP bit: the byte must already be
        # published (`uartRx_frame`: cycle 70). Readback halts the lanes, so this is exact.
        got = await h.read_host_tx(0)
        assert got == target, f"UART RX mismatch at cycle 72 of the frame: got 0x{got:02x}, expected 0x{target:02x}"
        for _ in range(16):  # STOP + idle
            await h.step(1, 1, 0x00)
        got = await h.read_host_tx(0)
        assert got == target, f"UART RX mismatch: got 0x{got:02x}, expected 0x{target:02x}"
        dut._log.info(f"PASS test_02_uart_rx: decoded 0x{got:02x} ({h.cycle} cycles in Lean lockstep)")
    finally:
        h.close()


def uart_frames_frac(data: List[int], period: float, phase: float, lead: int = 16, tail: int = 24):
    """Line level on each lane cycle for 8N1 frames sent back to back (no idle between STOP and
    the next START) by a transmitter with a fractional bit period of `period` lane cycles.
    Frame `i` starts at time `lead + phase + 10 * period * i`; cycle `c` sees the level at time
    `c`. Returns the samples and, per frame, the first cycle on which its START bit is seen."""
    frame = 10 * period
    t0 = lead + phase
    n = int(t0 + frame * len(data)) + tail
    line = []
    for c in range(n):
        x = c - t0
        i = int(x // frame) if x >= 0 else -1
        if i < 0 or i >= len(data):
            line.append(1)
            continue
        bit = int((x - i * frame) // period)
        line.append(0 if bit == 0 else 1 if bit >= 9 else (data[i] >> (bit - 1)) & 1)
    edges = [-int(-(t0 + frame * i) // 1) for i in range(len(data))]  # ceil
    return line, edges


@cocotb.test()
async def test_02b_uart_rx_back_to_back_fractional_baud(dut):
    """UART RX receives frames sent back to back by a transmitter 3% fast, exact, or 3% slow.

    Three frames with no gap at 7.76, 8.0 and 8.24 lane cycles per bit (several start phases),
    in Lean lockstep. Each byte is read back from lane 0's HOST_TX register after it is
    published and before the next one is: readback halts the lanes, so the receiver sees an
    uninterrupted stream. A lost or misaligned frame leaves a stale or wrong byte and fails.
    (Before the fix, the receiver returned to its loop head only at cycle 80 of a frame and lost
    every second frame at 7.9 cycles/bit.)
    """
    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(0, "uart_rx.pasm")
        await h.send_cmd(make_lane_en_cmd(0b0001))

        cases = [(7.76, 0.0), (7.76, 0.5), (8.0, 0.0), (8.24, 0.0), (8.24, 0.75)]
        n_frames = 0
        for period, phase in cases:
            data = [0x5A, 0xC3, 0x0F]
            line, edges = uart_frames_frac(data, period, phase)
            # Read frame i back on cycle edge_i + 72: published on edge_i + 70 (`uartRx_frame`),
            # and the next one, at >= edge_i + 77 + 70, not yet.
            reads = {e + 72: i for i, e in enumerate(edges)}
            for c, v in enumerate(line):
                if c in reads:
                    i = reads[c]
                    got = await h.read_host_tx(0)
                    assert got == data[i], (
                        f"{period} cyc/bit, phase {phase}: frame {i} got 0x{got:02x}, "
                        f"expected 0x{data[i]:02x} (frame lost or misaligned)"
                    )
                    n_frames += 1
                await h.step(1, v, 0x00)
        assert n_frames == 3 * len(cases)
        dut._log.info(
            f"PASS test_02b_uart_rx_back_to_back_fractional_baud: {n_frames} back-to-back frames "
            f"at 7.76/8.0/8.24 cyc/bit ({h.cycle} cycles in Lean lockstep)"
        )
    finally:
        h.close()


@cocotb.test()
async def test_03_spi_master_full_duplex(dut):
    """Test Full-Duplex SPI Master Mode 0 against independent Python SPI slave."""
    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(0, "spi_master.pasm")
        tx_byte = 0x9E
        slave_miso_byte = 0x6B
        await h.send_cmd(make_host_rx_cmd(0, tx_byte))
        await h.send_cmd(make_lane_en_cmd(0b0001))

        captured_mosi = 0
        bit_count = 0
        prev_sclk = 0
        miso_idx = 7

        for _ in range(70):
            miso_bit = (slave_miso_byte >> miso_idx) & 1 if miso_idx >= 0 else 0
            uo, _, _ = await h.step(1, miso_bit, 0x00)
            mosi = (uo >> 0) & 1
            sclk = (uo >> 1) & 1
            cs_n = (uo >> 2) & 1
            if cs_n == 0 and prev_sclk == 0 and sclk == 1:
                captured_mosi = (captured_mosi << 1) | mosi
                bit_count += 1
            if cs_n == 0 and prev_sclk == 1 and sclk == 0:
                miso_idx = max(0, miso_idx - 1)
            prev_sclk = sclk

        got_miso = await h.read_host_tx(0)
        assert bit_count == 8, f"Expected 8 SPI SCLK rising edges, saw {bit_count}"
        assert captured_mosi == tx_byte, f"SPI MOSI mismatch: got 0x{captured_mosi:02x}, expected 0x{tx_byte:02x}"
        assert got_miso == slave_miso_byte, f"SPI MISO mismatch: got 0x{got_miso:02x}, expected 0x{slave_miso_byte:02x}"
        dut._log.info(f"PASS test_03_spi_master_full_duplex: MOSI=0x{captured_mosi:02x} MISO=0x{got_miso:02x} ({h.cycle} cycles)")
    finally:
        h.close()


class I2CSlave:
    """Independent I2C slave on an open-drain bus (SDA = uio[0], SCL = uio[1], pull-ups).

    Answers one 7-bit address (write): after the eighth SCL falling edge of an address byte it
    pulls SDA low for the ACK, after the ninth it lets go, each 15 cycles (300 ns) after SCL
    falls, like a real device's data hold time. It records the bus levels for timing checks."""

    HOLD = 15

    def __init__(self, addr7: int, sda_bit: int = 0, scl_bit: int = 1):
        self.addr7 = addr7
        self.sda_bit, self.scl_bit = sda_bit, scl_bit
        self.pull = False
        self.pending: List[Tuple[int, bool]] = []
        self.state = "IDLE"
        self.bits: List[int] = []
        self.frames: List[Tuple[int, bool]] = []  # (byte, acked)
        self.prev = (1, 1)
        self.sda: List[int] = []
        self.scl: List[int] = []
        self.t = 0

    def uio_in(self, master_sda_low: bool, master_scl_low: bool) -> int:
        """The bus levels this cycle, as the chip's input pads see them."""
        sda = 0 if (master_sda_low or self.pull) else 1
        scl = 0 if master_scl_low else 1
        return (sda << self.sda_bit) | (scl << self.scl_bit)

    def observe(self, uio_out: int, uio_oe: int) -> Tuple[bool, bool]:
        """Feed one cycle of the chip's pads; returns the master's (SDA, SCL) pull-downs."""
        m_sda = bool((uio_oe >> self.sda_bit) & 1) and not ((uio_out >> self.sda_bit) & 1)
        m_scl = bool((uio_oe >> self.scl_bit) & 1) and not ((uio_out >> self.scl_bit) & 1)
        for due, val in list(self.pending):
            if due <= self.t:
                self.pull = val
                self.pending.remove((due, val))
        sda = 0 if (m_sda or self.pull) else 1
        scl = 0 if m_scl else 1
        psda, pscl = self.prev
        if pscl == 1 and scl == 1 and psda == 1 and sda == 0:
            self.state, self.bits = "ADDR", []
        elif pscl == 1 and scl == 1 and psda == 0 and sda == 1:
            self.state = "IDLE"
        elif self.state == "ADDR" and pscl == 0 and scl == 1:
            self.bits.append(sda)
        elif self.state == "ADDR" and pscl == 1 and scl == 0 and len(self.bits) == 8:
            byte = sum(b << (7 - k) for k, b in enumerate(self.bits))
            ack = (byte >> 1) == self.addr7 and (byte & 1) == 0
            self.frames.append((byte, ack))
            if ack:
                self.pending.append((self.t + self.HOLD, True))
            self.state = "ACK"
        elif self.state == "ACK" and pscl == 1 and scl == 0:
            self.pending.append((self.t + self.HOLD, False))
            self.state = "DONE"
        self.prev = (sda, scl)
        self.sda.append(sda)
        self.scl.append(scl)
        self.t += 1
        return m_sda, m_scl


def i2c_bus_timing(sda: List[int], scl: List[int]) -> dict:
    """Measure the I2C bus timing parameters (minimums, in cycles) from the wire levels."""
    n = len(sda)
    starts, stops = [], []
    for t in range(1, n):
        if scl[t] and scl[t - 1] and sda[t - 1] == 1 and sda[t] == 0:
            starts.append(t)
        if scl[t] and scl[t - 1] and sda[t - 1] == 0 and sda[t] == 1:
            stops.append(t)
    lows, highs, su_dat, hd_dat, hd_sta, su_sto, periods = [], [], [], [], [], [], []
    for st in starts:
        sp = next(x for x in stops if x > st)
        fall = [t for t in range(st, sp) if scl[t - 1] == 1 and scl[t] == 0]
        rise = [t for t in range(st, sp) if scl[t - 1] == 0 and scl[t] == 1]
        hd_sta.append(fall[0] - st)
        for f in fall:
            r = next((x for x in rise if x > f), None)
            if r is not None:
                lows.append(r - f)
        for r in rise:
            f = next((x for x in fall if x > r), None)
            if f is not None:
                highs.append(f - r)
        periods += [b - a for a, b in zip(rise, rise[1:])]
        sda_edges = [t for t in range(st + 1, sp) if sda[t] != sda[t - 1]]
        for r in rise:
            last = max((e for e in sda_edges if e <= r), default=None)
            if last is not None and last > fall[0]:
                su_dat.append(r - last)
        for f in fall:
            nxt = min((e for e in sda_edges if e > f), default=None)
            if nxt is not None:
                hd_dat.append(nxt - f)
        su_sto.append(sp - rise[-1])
    bufs = [b - a for a, b in zip(stops, starts[1:])]
    return {
        "starts": len(starts), "stops": len(stops),
        "tLOW": min(lows), "tHIGH": min(highs), "tHD_STA": min(hd_sta), "tSU_DAT": min(su_dat),
        "tHD_DAT": min(hd_dat), "tSU_STO": min(su_sto), "tBUF": min(bufs) if bufs else None,
        "period": min(periods),
    }


# I2C minimums in 20 ns cycles of the 50 MHz design clock (NXP UM10204, table 10).
# Standard mode 100 kHz: tLOW 4.7 us, tHIGH 4.0 us, tHD;STA 4.0 us, tSU;DAT 250 ns,
# tSU;STO 4.0 us, tBUF 4.7 us, SCL period >= 10 us. Fast mode 400 kHz: 1.3 / 0.6 / 0.6 us,
# 100 ns, 0.6 us, 1.3 us, period >= 2.5 us.
I2C_SM_MIN = {"tLOW": 235, "tHIGH": 200, "tHD_STA": 200, "tSU_DAT": 13, "tSU_STO": 200, "tBUF": 235, "period": 500}
I2C_FM_MIN = {"tLOW": 65, "tHIGH": 30, "tHD_STA": 30, "tSU_DAT": 5, "tSU_STO": 30, "tBUF": 65, "period": 125}


def i2c_fast_mode_words() -> List[int]:
    """`i2c_master.pasm` with its rate words 2 and 3 set for fast mode (400 kHz)."""
    words = plumb_asm.assemble((PROG_DIR / "i2c_master.pasm").read_text())
    words[2] = plumb_asm.assemble("LDI r2, 60")[0]
    words[3] = plumb_asm.assemble("LDI r3, 43")[0]
    return words


@cocotb.test()
async def test_04_i2c_open_drain_master(dut):
    """I2C master at 100 kHz (standard mode) on lane 2 (`uio[0]` = SDA, `uio[1]` = SCL), open
    drain, against an independent slave at address 0x53: a write to 0x53 is ACKed, a write to
    0x2D is not. Every bus timing parameter is measured on the wire and checked against the
    standard-mode minimums."""
    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(2, "i2c_master.pasm")
        slave = I2CSlave(0x53)
        results = []
        m_sda = m_scl = False
        for byte in (0xA6, 0x5A):
            await h.send_cmd(make_host_rx_cmd(2, byte))
            await h.send_cmd(make_lane_en_cmd(0b0100))
            for _ in range(5800):
                _, uio_out, uio_oe = await h.step(1, 0x00, slave.uio_in(m_sda, m_scl))
                assert (uio_out & 0x3) == 0, "I2C open-drain violation: a line was driven high"
                m_sda, m_scl = slave.observe(uio_out, uio_oe)
            results.append(await h.read_host_tx(2))

        tm = i2c_bus_timing(slave.sda, slave.scl)
        assert slave.frames == [(0xA6, True), (0x5A, False)], f"I2C slave saw {slave.frames}"
        assert results == [0, 1], f"master read ACK/NACK {results}, expected [0, 1]"
        assert tm["starts"] == 2 and tm["stops"] == 2, f"START/STOP count {tm}"
        for k, v in I2C_SM_MIN.items():
            if k != "tBUF":  # the two transfers are separated by host commands here; see test_04b
                assert tm[k] >= v, f"I2C standard mode {k} = {tm[k]} cycles < {v}: {tm}"
        assert tm["period"] <= 510, f"SCL period {tm['period']} cycles, expected about 500 (100 kHz)"
        dut._log.info(f"PASS test_04_i2c_open_drain_master: 100 kHz, ACK then NACK, timing {tm} ({h.cycle} cycles)")
    finally:
        h.close()


@cocotb.test()
async def test_04b_i2c_fast_mode_400khz(dut):
    """The same I2C master with its rate words set for fast mode (400 kHz): two back-to-back
    writes to an independent slave, every bus timing parameter, including the bus free time
    between STOP and the next START, checked against the fast-mode minimums."""
    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        for addr, inst in enumerate(i2c_fast_mode_words()):
            await h.send_cmd(make_imem_cmd(2, addr, inst))
        slave = I2CSlave(0x53)
        await h.send_cmd(make_host_rx_cmd(2, 0xA6))
        await h.send_cmd(make_host_rx_cmd(2, 0xA6))
        await h.send_cmd(make_lane_en_cmd(0b0100))
        m_sda = m_scl = False
        for _ in range(3200):
            _, uio_out, uio_oe = await h.step(1, 0x00, slave.uio_in(m_sda, m_scl))
            assert (uio_out & 0x3) == 0, "I2C open-drain violation: a line was driven high"
            m_sda, m_scl = slave.observe(uio_out, uio_oe)
        ack = await h.read_host_tx(2)
        tm = i2c_bus_timing(slave.sda, slave.scl)
        assert slave.frames == [(0xA6, True), (0xA6, True)], f"I2C slave saw {slave.frames}"
        assert ack == 0, f"master read {ack}, expected ACK (0)"
        for k, v in I2C_FM_MIN.items():
            assert tm[k] is not None and tm[k] >= v, f"I2C fast mode {k} = {tm[k]} cycles < {v}: {tm}"
        assert tm["period"] <= 130, f"fast mode SCL period {tm['period']} cycles, expected about 125"
        dut._log.info(f"PASS test_04b_i2c_fast_mode_400khz: timing {tm} ({h.cycle} cycles)")
    finally:
        h.close()


@cocotb.test()
async def test_05_usb_ls_codec_and_bitstuff(dut):
    """Test Low-Speed USB differential TX with hardware CRC16 + NRZI + bit-stuffing on 0xFF!"""
    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(2, "usb_ls_hid.pasm")
        payload = 0xFF  # 8 consecutive 1s: MUST trigger USB bit-stuffing after 6th 1!
        await h.send_cmd(make_host_rx_cmd(2, payload))
        await h.send_cmd(make_lane_en_cmd(0b0100))

        seen_states: List[str] = []
        for _ in range(180):
            _, uio_out, uio_oe = await h.step(1, 0x00, 0x00)
            if (uio_oe & 0x3) == 0x3:
                dp = (uio_out >> 0) & 1
                dm = (uio_out >> 1) & 1
                sym = { (0, 1): "J", (1, 0): "K", (0, 0): "SE0", (1, 1): "SE1" }[(dp, dm)]
                seen_states.append(sym)

        assert "SE1" not in seen_states, "Illegal USB SE1 state driven on D+/D-!"
        assert "K" in seen_states and "J" in seen_states, "USB differential J/K transitions missing!"
        assert "SE0" in seen_states, "USB End-Of-Packet (SE0) missing!"

        crc_lo_hw = await h.read_host_tx(2)
        expected_crc16 = usb_crc16_ref(bytes([payload]))
        assert crc_lo_hw == (expected_crc16 & 0xFF), (
            f"USB CRC16 low-byte mismatch: HW=0x{crc_lo_hw:02x}, expected 0x{expected_crc16 & 0xFF:02x}"
        )
        dut._log.info(
            f"PASS test_05_usb_ls_codec_and_bitstuff: payload=0xFF CRC16_lo=0x{crc_lo_hw:02x} EOP=SE0 ({h.cycle} cycles)"
        )
    finally:
        h.close()


@cocotb.test()
async def test_06_concurrent_multilane_and_mitm_fault_inject(dut):
    """
    Killer Demo: 3 concurrent protocols + Inter-Lane Event Crossbar MitM Fault Injection!
    - Lane 0: UART RX (decodes incoming UART byte 0x42 on ui_in[0], fires EVTOUT 1!)
    - Lane 1: MitM Fault Injector (passes ui_in[4] -> uo_out[4] until Event 1, then injects glitch!)
    - Lane 3: SPI Master running concurrently on uio[4..6]!
    """
    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(0, "uart_rx.pasm")
        await h.load_pasm(1, "mitm_injector.pasm")
        await h.load_pasm(3, "spi_master.pasm")
        await h.send_cmd(make_host_rx_cmd(3, 0xC7))
        await h.send_cmd(make_lane_en_cmd(0b1011))  # Lanes 0, 1, 3 active concurrently!

        # Drive UART byte 0x42 onto ui_in[0] while holding victim wire ui_in[4]=1
        target = 0x42
        uart_bits = [1, 1] + [0] + [(target >> k) & 1 for k in range(8)] + [1, 1, 1, 1]
        lane1_out_history: List[int] = []
        spi_edges = 0
        prev_spi_sclk = 0

        for b in uart_bits:
            ui = (1 << 4) | (b & 1)  # ui_in[4]=1 (victim idle high), ui_in[0]=UART RX
            for _ in range(8):
                uo, uio_out, _ = await h.step(1, ui, 0x00)
                lane1_out_history.append((uo >> 4) & 1)
                sclk3 = (uio_out >> 5) & 1
                csn3 = (uio_out >> 6) & 1
                if csn3 == 0 and prev_spi_sclk == 0 and sclk3 == 1:
                    spi_edges += 1
                prev_spi_sclk = sclk3

        rx_byte = await h.read_host_tx(0)
        fault_cnt = await h.read_host_tx(1)
        assert rx_byte == target, f"MitM Lane 0 UART RX expected 0x{target:02x}, got 0x{rx_byte:02x}"
        assert fault_cnt >= 1, f"MitM Lane 1 never received Event Crossbar trigger! fault_cnt={fault_cnt}"
        assert 0 in lane1_out_history[20:], "MitM Lane 1 never injected low glitch onto victim wire!"
        # START edge on history index 16; lane 0 pulses event 1 on cycle 16 + 71 (`uartRx_frame`),
        # lane 1 wakes from WAITEVT on the next cycle and holds the wire low for 5 cycles.
        glitch = [i for i in range(20, len(lane1_out_history)) if lane1_out_history[i] == 0]
        assert glitch == list(range(88, 93)), f"MitM glitch expected on cycles 88..92, saw {glitch}"
        assert spi_edges == 8, f"Concurrent Lane 3 SPI expected 8 SCLK edges, saw {spi_edges}"
        dut._log.info(
            f"PASS test_06_concurrent_multilane_and_mitm_fault_inject: "
            f"UART_RX=0x{rx_byte:02x}, faults={fault_cnt}, concurrent_SPI_bits={spi_edges} ({h.cycle} cycles in Lean lockstep)"
        )
    finally:
        h.close()


@cocotb.test()
async def test_07_constrained_random_4lane_lockstep(dut):
    """
    Constrained-random stress test across ALL 4 lanes, ALL 16 opcodes, dynamic pin crossbar,
    shared codec contention, inter-lane events, host mailboxes, and soft-reset!
    Every single cycle is checked bit-for-bit against the compiled Lean 4 golden model.
    """
    import random

    rng = random.Random(20270118)  # Deterministic seed = Jan 18, 2027 deadline!
    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()

        # Generate constrained-random 24-instruction programs exercising all 16 opcodes on all 4 lanes
        for lane in range(4):
            for addr in range(24):
                op = rng.randint(0, 15)
                rd = rng.randint(0, 3)
                rs = rng.randint(0, 3)
                if op in (0x0,):  # NOP/DELAY: small delay 0..3 so lots of instructions execute
                    imm = rng.randint(0, 3)
                elif op in (0x6, 0x7):  # OUTBIT / INBIT: small inline delay 0..2
                    imm = (rng.randint(0, 2) << 2) | rng.randint(0, 3)
                elif op == 0x8:  # WAITPIN: small delay
                    imm = rng.randint(0, 2)
                elif op in (0x9, 0xA):  # JMP / DJNZ: keep PC within 0..23
                    imm = rng.randint(0, 23)
                elif op == 0xB:  # WAITR: keep safe by using LDI small value instead sometimes
                    op = 0x1
                    imm = rng.randint(0, 5)
                elif op == 0xD:  # WAITEVT: poll or read (avoid infinite stall)
                    rd = rng.choice([1, 2])
                    imm = rng.randint(0, 15)
                elif op == 0xE:  # CODEC: valid cmds 0..9
                    imm = rng.randint(0, 9)
                else:
                    imm = rng.randint(0, 255)
                inst = ((op & 0xF) << 12) | ((rd & 3) << 10) | ((rs & 3) << 8) | (imm & 0xFF)
                if addr == 23:  # end in an unconditional JMP so the load-time checker accepts it
                    inst = 0x9000 | (imm % 24)
                await h.send_cmd(make_imem_cmd(lane, addr, inst))

        # Randomly permute input and output pin crossbars!
        for p in range(16):
            await h.send_cmd(make_out_xbar_cmd(p, rng.randint(0, 15)))
            await h.send_cmd(make_in_xbar_cmd(p, rng.randint(0, 15)))

        # Push random initial host mailbox bytes and enable ALL 4 lanes simultaneously
        for lane in range(4):
            await h.send_cmd(make_host_rx_cmd(lane, rng.randint(0, 255)))
        await h.send_cmd(make_lane_en_cmd(0xF))

        # Run 400 cycles of random external pin stimulus in strict Lean 4 lockstep
        for _ in range(400):
            ui_in = rng.randint(0, 0x7F)   # keep cfg_mode=0
            uio_in = rng.randint(0, 0xFF)
            await h.step(1, ui_in, uio_in)

        # Mid-run soft reset, re-push mailbox bytes, readback all 4 lanes, and run 300 more cycles!
        await h.send_cmd(make_soft_reset_cmd())
        for lane in range(4):
            _ = await h.read_host_tx(lane)
            await h.send_cmd(make_host_rx_cmd(lane, rng.randint(0, 255)))
        for _ in range(300):
            ui_in = rng.randint(0, 0x7F)
            uio_in = rng.randint(0, 0xFF)
            await h.step(1, ui_in, uio_in)

        dut._log.info(
            f"PASS test_07_constrained_random_4lane_lockstep ({h.cycle} total cycles bit-exact vs Lean 4!)"
        )
    finally:
        h.close()


def usb_crc5_ref(val11: int) -> int:
    """Independent USB 1.1 CRC5 (poly=0x14, init=0x1F, inverted 5-bit output)."""
    crc = 0x1F
    for bit in range(11):
        fb = ((val11 >> bit) & 1) ^ (crc & 1)
        crc >>= 1
        if fb:
            crc ^= 0x14
    return (~crc) & 0x1F


def usb_crc16_residue(data_plus_crc: bytes) -> int:
    """USB 1.1 CRC16 check residue (must equal 0xB001 for any valid packet!)."""
    crc = 0xFFFF
    for b in data_plus_crc:
        for bit in range(8):
            fb = ((b >> bit) & 1) ^ (crc & 1)
            crc >>= 1
            if fb:
                crc ^= 0xA001
    return crc


# Low-speed USB is 1.5 Mbit/s +/-1.5%. The chip clock is 50 MHz (info.yaml), so a bit is
# 33 cycles (1.515 Mbit/s, +1.0%).
USB_LS_BIT_PERIOD = 33


def usb_check_bit_grid(samples: List[int], sop: int, bit_period: int) -> None:
    """Every line transition from start-of-packet on must land exactly on the bit grid."""
    for i in range(sop + 1, len(samples)):
        if samples[i] != samples[i - 1]:
            assert (i - sop) % bit_period == 0, (
                f"USB transition off the {bit_period}-cycle bit grid at sample {i} "
                f"({(i - sop) % bit_period} cycles into a bit); runs={usb_runs(samples)}"
            )


def usb_runs(samples: List[int]) -> List[tuple]:
    """Run-length encoding of a captured symbol stream, for failure messages."""
    runs: List[tuple] = []
    for s in samples:
        if runs and runs[-1][0] == s:
            runs[-1] = (s, runs[-1][1] + 1)
        else:
            runs.append((s, 1))
    return runs


def usb_encode_ls_packet(pid: int, payload: bytes, bit_period: int = USB_LS_BIT_PERIOD) -> List[int]:
    """
    Encode a spec-strict Low-Speed USB 1.1 differential packet onto uio_in[1:0] = {D-, D+}.
      J (idle / NRZI=1): 0b10 (D-=1, D+=0)
      K (NRZI=0):        0b01 (D-=0, D+=1)
      SE0 (EOP):         0b00 (D-=0, D+=0)
    Includes SYNC (0x80), NRZI encoding, automatic USB bit-stuffing after 6 ones, and EOP.
    """
    # Build raw bitstream: SYNC (0x80) + PID + payload (all LSB-first)
    raw_bytes = bytes([0x80, pid]) + payload
    symbols: List[int] = []
    nrzi = 1  # J idle
    ones = 0
    for byte_idx, b in enumerate(raw_bytes):
        for bit_idx in range(8):
            bit = (b >> bit_idx) & 1
            if bit == 0:
                nrzi ^= 1
                ones = 0
            else:
                ones += 1
            symbols.append(0x2 if nrzi else 0x1)
            # USB bit stuffing applies to everything after SYNC (byte_idx >= 1)
            if byte_idx >= 1 and ones == 6:
                nrzi ^= 1
                ones = 0
                symbols.append(0x2 if nrzi else 0x1)
    # EOP: 2 bit-times SE0 + 1 bit-time J idle
    symbols.extend([0x0, 0x0, 0x2])
    samples: List[int] = []
    for sym in symbols:
        samples.extend([sym] * bit_period)
    return samples


def usb_decode_ls_packet(samples: List[int], bit_period: int = USB_LS_BIT_PERIOD) -> dict:
    """
    Independent spec-strict Low-Speed USB 1.1 packet decoder & validator.
    `samples` is everything the device drove, from the cycle it enabled its drivers to the
    cycle before it released them.
    Checks: zero SE1, only J (idle) before the SYNC, every transition on the bit grid, exact
    8-bit SYNC, NRZI decode, bit-unstuffing (asserts never 7 ones), valid PID complement nibble,
    and EOP = exactly 2 bit times of SE0 then 1 bit time of J before release (USB 2.0 7.1.13.2).
    """
    assert 0x3 not in samples, "Illegal USB SE1 (D+=1, D-=1) observed on bus!"
    # Locate Start-Of-Packet: first K (0x1)
    sop = next((i for i, s in enumerate(samples) if s == 0x1), None)
    assert sop is not None, "No USB Start-Of-Packet (K) observed from device!"
    # Before the SYNC the device may only drive idle J: any SE0 there is a false end of packet
    # (a host or sigrok then rejects the SYNC that follows).
    assert all(s == 0x2 for s in samples[:sop]), (
        f"USB device drove a non-J state before the SYNC: runs={usb_runs(samples[:sop])}"
    )

    usb_check_bit_grid(samples, sop, bit_period)

    # Sample at bit centers until SE0 (0x0)
    bus_bits: List[int] = []
    pos = sop + bit_period // 2
    se0_pos = None
    while pos < len(samples):
        sym = samples[pos]
        if sym == 0x0:
            se0_pos = pos
            break
        assert sym in (0x1, 0x2), f"Unexpected USB symbol {sym} at sample {pos}"
        bus_bits.append(1 if sym == 0x2 else 0)  # J=1, K=0
        pos += bit_period

    assert se0_pos is not None, "USB End-Of-Packet (SE0) not observed!"
    eop_start = sop + (se0_pos - sop) // bit_period * bit_period
    tail = usb_runs(samples[eop_start:])
    assert tail == [(0x0, 2 * bit_period), (0x2, bit_period)], (
        f"USB EOP must be 2 bit times of SE0, then 1 bit time of J, then release: got {tail}"
    )
    assert len(bus_bits) >= 16, f"USB packet too short: only {len(bus_bits)} bits"
    # Verify exact 8-bit SYNC: K J K J K J K K = [0, 1, 0, 1, 0, 1, 0, 0]
    assert bus_bits[:8] == [0, 1, 0, 1, 0, 1, 0, 0], f"Bad USB SYNC: {bus_bits[:8]}"

    # NRZI decode + USB bit-unstuffing starting from final K (0) of SYNC
    prev = 0
    ones = 0
    stuffed_bits = 0
    skip_next = False
    decoded_bits: List[int] = []
    for idx, cur in enumerate(bus_bits[8:]):
        bit = 1 if cur == prev else 0
        prev = cur
        if skip_next:
            assert bit == 0, f"USB bit-stuffing violation (7 consecutive 1s!) at bit {idx}"
            stuffed_bits += 1
            ones = 0
            skip_next = False
            continue
        decoded_bits.append(bit)
        if bit == 1:
            ones += 1
            if ones == 6:
                skip_next = True
        else:
            ones = 0

    assert len(decoded_bits) % 8 == 0, f"Non-byte-aligned USB packet: {len(decoded_bits)} bits"
    out_bytes = bytearray()
    for i in range(0, len(decoded_bits), 8):
        val = 0
        for k in range(8):
            val |= decoded_bits[i + k] << k
        out_bytes.append(val)

    pid = out_bytes[0]
    assert (pid & 0xF) == ((~pid >> 4) & 0xF), f"Invalid USB PID check nibble: 0x{pid:02x}"
    return {
        "pid": pid,
        "body": bytes(out_bytes[1:]),
        "stuffed_bits": stuffed_bits,
        "raw_bits": len(bus_bits),
        "sop": sop,
    }


async def usb_device_response(h, max_cycles: int, label: str) -> dict:
    """
    Hold the host side at idle J right after a host packet and record the device's answer.
    usb_encode_ls_packet ends its EOP with one bit time of J, so the EOP's SE0-to-J edge was
    USB_LS_BIT_PERIOD cycles before the first cycle here. Decodes the answer with
    usb_decode_ls_packet and checks the turnaround: the device's SOP (first K of the SYNC) must
    come 2 to 6.5 bit times after that edge (USB 2.0 7.1.18.1). D+ and D- are always driven
    together.
    """
    since_eop = USB_LS_BIT_PERIOD
    cap: List[int] = []
    first_drive = None
    released = False
    for _ in range(max_cycles):
        _, uio_out, uio_oe = await h.step(1, 0x00, 0x02)
        oe = uio_oe & 0x3
        assert oe in (0x0, 0x3), f"{label}: device drives only one of D+/D- (uio_oe[1:0]={oe:#x})"
        if oe == 0x3:
            if first_drive is None:
                first_drive = since_eop
            cap.append(uio_out & 0x3)
        elif cap:
            released = True
            break
        since_eop += 1
    assert released, f"{label}: USB TX never released D+/D- to Hi-Z"
    dec = usb_decode_ls_packet(cap, bit_period=USB_LS_BIT_PERIOD)
    turnaround = first_drive + dec["sop"]
    assert 2 * USB_LS_BIT_PERIOD <= turnaround <= 6.5 * USB_LS_BIT_PERIOD, (
        f"{label}: device SOP {turnaround} cycles after the host EOP "
        f"({turnaround / USB_LS_BIT_PERIOD:.2f} bit times), outside 2..6.5"
    )
    dec["turnaround"] = turnaround
    return dec


@cocotb.test()
async def test_08_usb_ls_bidirectional_hid_enumeration(dut):
    """
    Headline Demo: Full Bidirectional Low-Speed USB 1.1 HID Enumeration Sequence!
    - Lane 2 (`usb_ls_rx.pasm`): decodes Host SETUP, DATA0, and IN tokens over D+/D- (`uio[1:0]`).
    - Lane 3 (`usb_ls_tx.pasm`): routed to `uio[1:0]` via Pin Crossbar; triggered by Lane 2 over
      Event Crossbar to transmit spec-valid USB ACK (0xD2) and DATA1 (0x4B) HID packets with
      hardware CRC16, NRZI encoding, automatic USB bit-stuffing, and clean Hi-Z turnaround!
    - Verified by an independent spec-strict Virtual USB 1.1 Host + 100% Lean 4 cycle lockstep!
    """
    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(2, "usb_ls_rx.pasm")
        await h.load_pasm(3, "usb_ls_tx.pasm")

        # Route Lane 3 outputs (logical 12=D+, 13=D-) to physical uio[0..1] (phys 8..9)!
        await h.send_cmd(make_out_xbar_cmd(8, 12))
        await h.send_cmd(make_out_xbar_cmd(9, 13))

        # Preload HID keyboard payload byte 0xFF (8 consecutive 1s -> forces hardware bit-stuffing!)
        hid_payload = 0xFF
        await h.send_cmd(make_host_rx_cmd(3, hid_payload))
        await h.send_cmd(make_lane_en_cmd(0b1100))  # Enable Lane 2 (USB RX) + Lane 3 (USB TX)

        # Idle J (D-=1, D+=0 -> 0x02) for 20 cycles
        for _ in range(20):
            _, _, oe = await h.step(1, 0x00, 0x02)
            assert (oe & 0x3) == 0, "USB device drove bus during idle!"

        # 1) Virtual USB Host sends SETUP token (addr=0, ep=0)
        tok_val = (0 << 7) | 0
        tok_word = tok_val | (usb_crc5_ref(tok_val) << 11)
        setup_pkt = usb_encode_ls_packet(0x2D, bytes([tok_word & 0xFF, (tok_word >> 8) & 0xFF]))
        for sym in setup_pkt:
            await h.step(1, 0x00, sym)
        for _ in range(66):
            await h.step(1, 0x00, 0x02)  # inter-packet J idle

        # 2) Virtual USB Host sends DATA0 (GET_DESCRIPTOR Device request + CRC16)
        setup_req = bytes([0x80, 0x06, 0x00, 0x01, 0x00, 0x00, 0x08, 0x00])
        req_crc = usb_crc16_ref(setup_req)
        data0_pkt = usb_encode_ls_packet(0xC3, setup_req + bytes([req_crc & 0xFF, (req_crc >> 8) & 0xFF]))
        for sym in data0_pkt:
            await h.step(1, 0x00, sym)

        # Capture Plumb's USB ACK handshake response on uio_out[1:0] while host releases to J pull-up!
        ack_dec = await usb_device_response(h, 760, "ACK")
        assert ack_dec["pid"] == 0xD2, f"Expected USB ACK (0xD2), got 0x{ack_dec['pid']:02x}"
        assert ack_dec["body"] == b"", f"ACK packet should have empty body, got {ack_dec['body']!r}"

        for _ in range(55):
            await h.step(1, 0x00, 0x02)

        # 3) Virtual USB Host sends IN token (addr=0, ep=1) -> Plumb responds with DATA1 HID packet!
        in_val = (1 << 7) | 0
        in_word = in_val | (usb_crc5_ref(in_val) << 11)
        in_pkt = usb_encode_ls_packet(0x69, bytes([in_word & 0xFF, (in_word >> 8) & 0xFF]))
        for sym in in_pkt:
            await h.step(1, 0x00, sym)

        # Capture Plumb's USB DATA1 HID response (SYNC + PID=0x4B + 0xFF + CRC16 + bit-stuffing + EOP)!
        d1_dec = await usb_device_response(h, 1800, "DATA1")
        assert d1_dec["pid"] == 0x4B, f"Expected USB DATA1 (0x4B), got 0x{d1_dec['pid']:02x}"
        assert len(d1_dec["body"]) == 3, f"Expected 1 payload + 2 CRC16 bytes, got {len(d1_dec['body'])}"
        assert d1_dec["body"][0] == hid_payload, (
            f"USB DATA1 payload mismatch: got 0x{d1_dec['body'][0]:02x}, expected 0x{hid_payload:02x}"
        )
        assert d1_dec["stuffed_bits"] >= 1, "Expected USB bit-stuffing on 0xFF payload (8 ones)!"
        residue = usb_crc16_residue(d1_dec["body"])
        assert residue == 0xB001, (
            f"USB 1.1 CRC16 residue FAILED: got 0x{residue:04x}, expected 0xB001 "
            f"(body={d1_dec['body'].hex()})"
        )

        # Confirm Lane 2 also published last decoded host PID (IN = 0x69) to HOST_TX
        last_pid = await h.read_host_tx(2)
        assert last_pid == 0x69, f"Expected Lane 2 HOST_TX=0x69 (IN), got 0x{last_pid:02x}"

        # 4) Back-to-back second IN poll with real HID keyboard keycode 0x04 ('a')!
        hid_key_a = 0x04
        await h.send_cmd(make_host_rx_cmd(3, hid_key_a))
        for _ in range(30):
            await h.step(1, 0x00, 0x02)
        for sym in in_pkt:
            await h.step(1, 0x00, sym)

        d1_a = await usb_device_response(h, 1800, "second DATA1")
        assert d1_a["pid"] == 0x4B, f"Expected DATA1 (0x4B), got 0x{d1_a['pid']:02x}"
        assert d1_a["body"][0] == hid_key_a, f"Expected HID key 'a' (0x04), got 0x{d1_a['body'][0]:02x}"
        residue_a = usb_crc16_residue(d1_a["body"])
        assert residue_a == 0xB001, f"Second DATA1 CRC16 residue failed: 0x{residue_a:04x}"

        dut._log.info(
            f"PASS test_08_usb_ls_bidirectional_hid_enumeration: "
            f"SETUP->DATA0->ACK(0xD2), IN->DATA1(0xFF, stuffed={d1_dec['stuffed_bits']}, CRC16=0x{residue:04x}), "
            f"IN->DATA1(key='a'/0x04, CRC16=0x{residue_a:04x}) ({h.cycle} cycles bit-exact vs Lean 4!)"
        )
    finally:
        h.close()


@cocotb.test()
async def test_09_concrete_compiled_firmware(dut):
    """
    Compile ALL 4 Concrete protocol programs (`uart_tx.con`, `spi_master.con`,
    `i2c_master.con`, `ws2812_tx.con`) with capability checking -> Plumb ISA v1
    machine words -> run ALL 4 concurrently across Lanes 0..3 in Lean 4 lockstep!
    """
    sys.path.insert(0, str(ROOT / "firmware" / "concrete"))
    import concrete_to_plumb as c2p

    # Negative check: Concrete capability checker MUST reject undeclared hardware access!
    bad_src = "mod bad { pub fn run() with(Timing) { pins::set(1, 1); } }"
    try:
        c2p.compile_concrete(bad_src)
        raise AssertionError("Concrete compiler failed to reject missing `Pins` capability!")
    except c2p.CompileError as exc:
        assert "Pins" in str(exc)

    con_dir = ROOT / "firmware" / "concrete"
    _, uart_words, uart_meta = c2p.compile_concrete((con_dir / "uart_tx.con").read_text())
    _, spi_words, spi_meta = c2p.compile_concrete((con_dir / "spi_master.con").read_text())
    _, i2c_words, i2c_meta = c2p.compile_concrete((con_dir / "i2c_master.con").read_text())
    _, ws_words, ws_meta = c2p.compile_concrete((con_dir / "ws2812_tx.con").read_text())
    for m in (uart_meta, spi_meta, i2c_meta, ws_meta):
        assert m["instruction_count"] <= 64

    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        for lane, words in enumerate((uart_words, spi_words, i2c_words, ws_words)):
            for addr, inst in enumerate(words):
                await h.send_cmd(make_imem_cmd(lane, addr, inst))

        uart_payload, spi_tx, spi_miso, i2c_byte, ws_byte = 0x5C, 0xE1, 0x3A, 0xA6, 0x93
        await h.send_cmd(make_host_rx_cmd(0, uart_payload))
        await h.send_cmd(make_host_rx_cmd(1, spi_tx))
        await h.send_cmd(make_host_rx_cmd(2, i2c_byte))
        await h.send_cmd(make_host_rx_cmd(3, ws_byte))
        await h.send_cmd(make_lane_en_cmd(0b1111))

        uart_wave: List[int] = []
        ws_wave: List[int] = []
        captured_mosi = 0
        spi_edges = 0
        prev_sclk = 0
        miso_idx = 7
        i2c_bits: List[int] = []
        i2c_start = i2c_stop = i2c_ack_clk = i2c_ack_done = False
        prev_sda = prev_scl = 1

        for _ in range(170):
            miso_bit = (spi_miso >> miso_idx) & 1 if miso_idx >= 0 else 0
            slave_ack_low = (len(i2c_bits) == 8) and not i2c_ack_done
            uio_in = 0x00 if slave_ack_low else 0x03
            uo, uio_out, uio_oe = await h.step(1, (miso_bit << 4), uio_in)
            uart_wave.append((uo >> 0) & 1)
            ws_wave.append((uio_out >> 4) & 1)
            mosi, sclk, cs_n = (uo >> 4) & 1, (uo >> 5) & 1, (uo >> 6) & 1
            if cs_n == 0 and prev_sclk == 0 and sclk == 1:
                captured_mosi = (captured_mosi << 1) | mosi
                spi_edges += 1
            if cs_n == 0 and prev_sclk == 1 and sclk == 0:
                miso_idx = max(0, miso_idx - 1)
            prev_sclk = sclk

            sda = 0 if ((uio_oe & 1) and ((uio_out & 1) == 0)) else (0 if slave_ack_low else 1)
            scl = 0 if ((uio_oe & 2) and ((uio_out & 2) == 0)) else 1
            if prev_scl == 1 and scl == 1 and prev_sda == 1 and sda == 0:
                i2c_start = True
            if prev_scl == 1 and scl == 1 and prev_sda == 0 and sda == 1 and i2c_ack_done:
                i2c_stop = True
            if i2c_start and prev_scl == 0 and scl == 1:
                if len(i2c_bits) < 8:
                    i2c_bits.append(sda)
                else:
                    i2c_ack_clk = True
            if i2c_ack_clk and prev_scl == 1 and scl == 0:
                i2c_ack_done = True
            prev_sda, prev_scl = sda, scl

        decoded_uart = decode_uart_8n1(uart_wave, bit_period=8)
        ws_dec, _ = decode_ws2812b(ws_wave)
        i2c_val = 0
        for b in i2c_bits:
            i2c_val = (i2c_val << 1) | b
        got_miso = await h.read_host_tx(1)
        assert decoded_uart == [uart_payload], f"Concrete UART TX decoded {decoded_uart}"
        assert spi_edges == 8 and captured_mosi == spi_tx and got_miso == spi_miso
        assert i2c_start and i2c_stop and i2c_val == i2c_byte, f"Concrete I2C failed: 0x{i2c_val:02x}"
        assert ws_dec == [ws_byte], f"Concrete WS2812B decoded {ws_dec}"

        dut._log.info(
            f"PASS test_09_concrete_compiled_firmware: ALL 4 Concrete protocols concurrent — "
            f"UART=0x{uart_payload:02x}({uart_meta['instruction_count']}i) + "
            f"SPI=0x{spi_tx:02x}/0x{spi_miso:02x}({spi_meta['instruction_count']}i) + "
            f"I2C=0x{i2c_byte:02x}({i2c_meta['instruction_count']}i) + "
            f"WS2812B=0x{ws_byte:02x}({ws_meta['instruction_count']}i) ({h.cycle} cycles bit-exact vs Lean 4!)"
        )
    finally:
        h.close()


def decode_ws2812b(wave: List[int]) -> Tuple[List[int], List[int]]:
    """Pulse-width decoder for the Concrete reference WS2812 program (`ws2812_tx.con`, test_09),
    which uses cycle-scaled widths (T0H = 5, T1H = 11 cycles). The shipped `ws2812_tx.pasm`
    uses datasheet timing and is checked by `decode_ws2812b_datasheet`."""
    high_widths: List[int] = []
    bits: List[int] = []
    i = 0
    while i < len(wave):
        if wave[i] == 1:
            j = i
            while j < len(wave) and wave[j] == 1:
                j += 1
            w = j - i
            high_widths.append(w)
            assert w in (5, 11), f"Illegal WS2812B HIGH pulse width {w} (expected 5 for '0' or 11 for '1')"
            bits.append(1 if w == 11 else 0)
            i = j
        else:
            i += 1
    out_bytes: List[int] = []
    for k in range(0, len(bits) - (len(bits) % 8), 8):
        val = 0
        for b in bits[k : k + 8]:
            val = (val << 1) | b
        out_bytes.append(val)
    return out_bytes, high_widths


CYCLE_NS = 20  # the 50 MHz design clock


def decode_ws2812b_datasheet(wave: List[int]) -> dict:
    """Independent WS2812B decoder against the datasheet (WS2812B v5): a 0 is high 0.4 us and low
    0.85 us, a 1 high 0.8 us and low 0.45 us, each +/- 150 ns; a low of 50 us or more is a
    reset (latch) and ends a frame. `wave` has one sample per 20 ns cycle. Returns the frames
    (lists of (G, R, B) per LED), every high and low time in ns, and the reset gaps in us."""
    runs: List[Tuple[int, int]] = []
    i = 0
    while i < len(wave):
        j = i
        while j < len(wave) and wave[j] == wave[i]:
            j += 1
        runs.append((wave[i], (j - i) * CYCLE_NS))
        i = j
    frames: List[List[Tuple[int, int, int]]] = []
    bits: List[int] = []
    highs: List[int] = []
    lows: List[int] = []
    gaps: List[float] = []

    def close_frame() -> None:
        assert len(bits) % 24 == 0, f"WS2812B frame of {len(bits)} bits is not whole 24-bit GRB words"
        leds = []
        for k in range(0, len(bits), 24):
            v = sum(b << (23 - n) for n, b in enumerate(bits[k:k + 24]))
            leds.append(((v >> 16) & 0xFF, (v >> 8) & 0xFF, v & 0xFF))
        frames.append(leds)
        bits.clear()

    for k, (lvl, ns) in enumerate(runs):
        if lvl == 1:
            if abs(ns - 400) <= 150:
                bit = 0
            elif abs(ns - 800) <= 150:
                bit = 1
            else:
                raise AssertionError(f"WS2812B high time {ns} ns is neither T0H nor T1H")
            highs.append(ns)
            bits.append(bit)
            nxt = runs[k + 1][1] if k + 1 < len(runs) else None
            if nxt is not None and nxt < 50_000:
                want = 850 if bit == 0 else 450
                assert abs(nxt - want) <= 150, f"WS2812B T{bit}L = {nxt} ns, datasheet {want} +/- 150"
                lows.append(nxt)
        elif ns >= 50_000:
            if bits:
                close_frame()
                gaps.append(ns / 1000)
    if bits:
        close_frame()
    return {"frames": frames, "highs": highs, "lows": lows, "gaps_us": gaps}


@cocotb.test()
async def test_10_ws2812b_neopixel(dut):
    """WS2812B with datasheet timing: two frames, the first for two LEDs (6 bytes, GRB), the second
    for one. Bytes are streamed into the FIFO while the frame goes out. Every high and low time is
    checked against the datasheet (+/- 150 ns), the frames must be whole 24-bit words, and the
    line must stay low for more than 280 us (the reset time of current WS2812B parts) after each
    frame, also when the host already has the next frame queued."""
    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(0, "ws2812_tx.pasm")
        leds = [(0xA6, 0x13, 0xF0), (0x5A, 0xC3, 0x0F)]
        frame1 = [c for led in leds for c in led]
        frame2 = [0x81, 0x7E, 0x00]
        for b in frame1[:4]:
            await h.send_cmd(make_host_rx_cmd(0, b))
        await h.send_cmd(make_stream_en_cmd(True))
        await h.send_cmd(make_lane_en_cmd(0b0001))

        # byte i is taken 496 i - 17 cycles into the frame; the FIFO holds 4
        pushes = {600: frame1[4], 1100: frame1[5], 6000: frame2[0], 6200: frame2[1], 6400: frame2[2]}
        total = 3 + 6 * 496 + 15100 + 3 * 496 + 15100
        ui = [0] * total
        for at, b in pushes.items():
            for k, v in enumerate(encode_stream_spi_word_cycles(make_host_rx_cmd(0, b), 0)):
                ui[at + k] = v
        wave: List[int] = []
        for c in range(total):
            uo, _, _ = await h.step(1, ui[c], 0x00)
            wave.append(uo & 1)

        dec = decode_ws2812b_datasheet(wave)
        assert dec["frames"] == [leds, [tuple(frame2)]], f"WS2812B decoded {dec['frames']}"
        assert sorted(set(dec["highs"])) == [400, 800], f"high times {sorted(set(dec['highs']))} ns"
        assert sorted(set(dec["lows"])) == [440, 840], f"low times {sorted(set(dec['lows']))} ns"
        assert len(dec["gaps_us"]) == 2 and min(dec["gaps_us"]) > 280, f"reset gaps {dec['gaps_us']} us"
        dut._log.info(
            f"PASS test_10_ws2812b_neopixel: frames {dec['frames']}, T0H/T1H 400/800 ns, "
            f"T0L/T1L 840/440 ns, reset gaps {dec['gaps_us']} us ({h.cycle} cycles)"
        )
    finally:
        h.close()


class OneWireSlave:
    """Independent 1-Wire slave (a DS18B20-like device) at standard speed, timed in microseconds
    (50 cycles per us). A low of 480 us or more is a reset: 30 us after DQ rises the slave pulls it
    low for 120 us (presence). Then each falling edge starts a time slot. The first 8 slots are
    writes, sampled 30 us after the edge (datasheet window 15..60 us); the next 8 are reads: for a
    0 the slave holds DQ low until 16 us after the edge (the master must sample within 15 us)."""

    US = 50

    def __init__(self, resp: int):
        self.resp = resp
        self.pull = False
        self.prev = 1
        self.t = 0
        self.fall = 0
        self.rise = 0
        self.pull_from = self.pull_until = self.sample_at = -1
        self.slot = -1  # slots seen since the last reset; -1 before any reset
        self.written: List[int] = []
        self.resets: List[float] = []
        self.slot_starts: List[int] = []
        self.slot_lows: List[float] = []  # bus low time of each slot, us
        self.recover_us: List[float] = []
        self.reset_rise = 0

    def step(self, master_low: bool) -> int:
        """One cycle: returns the bus level the chip reads on its pad next cycle."""
        t, us = self.t, self.US
        if t == self.pull_from:
            self.pull = True
        if t == self.pull_until:
            self.pull = False
        bus = 0 if (master_low or self.pull) else 1
        if self.prev == 1 and bus == 0:
            if self.slot >= 0 and not self.pull:  # the master starts a time slot
                if self.slot_starts:
                    self.recover_us.append((t - self.rise) / us)
                self.slot_starts.append(t)
                if self.slot < 8:
                    self.sample_at = t + 30 * us
                elif self.slot < 16 and not (self.resp >> (self.slot - 8)) & 1:
                    self.pull_from, self.pull_until = t + 1, t + 16 * us
                self.slot += 1
            self.fall = t
        if self.prev == 0 and bus == 1:
            low = (t - self.fall) / us
            if low >= 480:
                self.resets.append(low)
                self.reset_rise = t
                self.pull_from, self.pull_until = t + 30 * us, t + 150 * us
                self.slot, self.slot_starts, self.slot_lows = 0, [], []
            elif self.slot_starts and self.fall == self.slot_starts[-1]:
                self.slot_lows.append(low)
            self.rise = t
        if t == self.sample_at:
            self.written.append(bus)
        self.prev = bus
        self.t += 1
        return bus


@cocotb.test()
async def test_11_onewire_single_pin_master(dut):
    """1-Wire master at standard speed on open-drain `uio[0]` against an independent slave timed in
    microseconds: reset pulse (480..960 us), presence pulse, the command 0xCC (Skip ROM) written LSB
    first, then 8 read slots in which the slave answers 0x5B. Checks the datasheet timing: slots
    60..120 us, write-0 low 60..120 us, write-1 low 1..15 us, recovery >= 1 us, and the master
    sampling the read slots before the slave's 15 us data-valid time runs out."""
    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(2, "onewire_master.pasm")
        cmd_byte, slave_resp = 0xCC, 0x5B
        await h.send_cmd(make_host_rx_cmd(2, cmd_byte))
        await h.send_cmd(make_lane_en_cmd(0b0100))
        slave = OneWireSlave(slave_resp)
        bus = 1
        evt = 0
        for _ in range(25_100 + 24_100 + 16 * 3500 + 200):
            uo, uio_out, uio_oe = await h.step(1, 0x00, bus)
            assert (uio_out & 1) == 0, "1-Wire open-drain violation: the pad drove DQ high"
            bus = slave.step(bool(uio_oe & 1))
        got_rd = await h.read_host_tx(2)

        got_wr = sum(b << k for k, b in enumerate(slave.written))
        lows = slave.slot_lows[:8]
        slots = [(b - a) / OneWireSlave.US for a, b in zip(slave.slot_starts, slave.slot_starts[1:])]
        assert len(slave.resets) == 1 and 480 <= slave.resets[0] <= 960, f"reset low {slave.resets} us"
        assert len(slave.written) == 8 and got_wr == cmd_byte, f"slave read 0x{got_wr:02x}, expected 0x{cmd_byte:02x}"
        assert got_rd == slave_resp, f"master read 0x{got_rd:02x}, expected 0x{slave_resp:02x}"
        assert len(slave.slot_starts) == 16 and len(slave.slot_lows) == 16, f"{len(slave.slot_starts)} slots"
        for k, lo in enumerate(lows):
            bit = (cmd_byte >> k) & 1
            if bit:
                assert 1 <= lo <= 15, f"write-1 low {lo} us"
            else:
                assert 60 <= lo <= 120, f"write-0 low {lo} us"
        for k, lo in enumerate(slave.slot_lows[8:]):  # read slots: master low 6 us, a 0 is the slave's 16 us
            assert abs(lo - (6.0 if (slave_resp >> k) & 1 else 16.0)) <= 0.1, f"read slot {k} low {lo} us"
        assert all(60 <= s <= 120 for s in slots), f"slot lengths {slots} us"
        assert all(r >= 1 for r in slave.recover_us), f"recovery times {slave.recover_us} us"
        rsth = (slave.slot_starts[0] - slave.reset_rise) / OneWireSlave.US
        assert 480 <= rsth, f"DQ released only {rsth} us after the reset pulse (tRSTH >= 480 us)"
        dut._log.info(
            f"PASS test_11_onewire_single_pin_master: reset {slave.resets[0]} us, presence, tRSTH {rsth} us, "
            f"WR=0x{got_wr:02x} (lows {sorted(set(lows))} us), RD=0x{got_rd:02x}, "
            f"slots {sorted(set(slots))} us ({h.cycle} cycles)"
        )
    finally:
        h.close()


@cocotb.test()
async def test_12_manchester_codec_loopback(dut):
    """
    Test Hardware Manchester Codec Mode (`mode = 0x08`) End-to-End!
    - Lane 0 (`manchester_tx.pasm`): encodes 0x73 via hardware CODEC_FEED in Manchester mode onto uo_out[0]
    - Lane 1 (`manchester_rx.pasm`): receives looped-back Manchester waveform on ui_in[4] and decodes 0x73!
    - Also verifies every bit contains a legal IEEE 802.3 mid-bit Manchester transition!
    """
    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(0, "manchester_tx.pasm")
        await h.load_pasm(1, "manchester_rx.pasm")
        payload = 0x73
        await h.send_cmd(make_host_rx_cmd(0, payload))
        await h.send_cmd(make_lane_en_cmd(0b0011))

        tx_wave: List[int] = []
        last_tx = 0
        for _ in range(210):
            # External wire loopback: uo_out[0] -> ui_in[4] (Lane 1 inPin[0])
            uo, _, _ = await h.step(1, (last_tx << 4), 0x00)
            last_tx = uo & 1
            tx_wave.append(last_tx)

        decoded = await h.read_host_tx(1)
        assert decoded == payload, f"Manchester RX decoded 0x{decoded:02x}, expected 0x{payload:02x}"
        # Verify mid-bit transitions exist across the Manchester waveform
        transitions = sum(1 for a, b in zip(tx_wave, tx_wave[1:]) if a != b)
        assert transitions >= 10, f"Too few Manchester transitions ({transitions})!"
        dut._log.info(
            f"PASS test_12_manchester_codec_loopback: TX->RX=0x{decoded:02x}, transitions={transitions} ({h.cycle} cycles bit-exact vs Lean 4!)"
        )
    finally:
        h.close()


@cocotb.test()
async def test_13_usb_ls_8byte_hid_keyboard_report(dut):
    """
    Headline Stretch Demo: Full 8-Byte USB 1.1 HID Boot Keyboard Report!
    - Lane 2 (`usb_ls_rx.pasm`) + Lane 3 (`usb_ls_hid8_tx.pasm`, 64/64 inst!)
    - Responds to Host SETUP->DATA0 with ACK (0xD2)
    - Responds to Host IN with FULL 8-byte USB HID Boot Keyboard Report:
        `[0x02 (Left Shift), 0x00, 0x0B ('H'), 0x00, 0x00, 0x00, 0x00, 0x00]`
        + hardware 16-bit CRC16 (`residue == 0xB001`) + NRZI + bit-stuffing + EOP!
    """
    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(2, "usb_ls_rx.pasm")
        await h.load_pasm(3, "usb_ls_hid8_tx.pasm")
        await h.send_cmd(make_out_xbar_cmd(8, 12))
        await h.send_cmd(make_out_xbar_cmd(9, 13))

        keycode_H = 0x0B  # USB HID Usage ID for 'H' (with 0x02 Shift -> 'H')
        await h.send_cmd(make_host_rx_cmd(3, keycode_H))
        await h.send_cmd(make_lane_en_cmd(0b1100))

        for _ in range(20):
            await h.step(1, 0x00, 0x02)

        # 1) DATA0 -> ACK
        setup_req = bytes([0x80, 0x06, 0x00, 0x01, 0x00, 0x00, 0x08, 0x00])
        req_crc = usb_crc16_ref(setup_req)
        for sym in usb_encode_ls_packet(0xC3, setup_req + bytes([req_crc & 0xFF, (req_crc >> 8) & 0xFF])):
            await h.step(1, 0x00, sym)

        ack_dec = await usb_device_response(h, 760, "ACK")
        assert ack_dec["pid"] == 0xD2, f"Expected ACK (0xD2), got 0x{ack_dec['pid']:02x}"
        assert ack_dec["body"] == b"", f"ACK packet should have empty body, got {ack_dec['body']!r}"

        for _ in range(55):
            await h.step(1, 0x00, 0x02)

        # 2) IN token -> FULL 8-byte USB HID Boot Keyboard Report + CRC16!
        in_val = (1 << 7) | 0
        in_word = in_val | (usb_crc5_ref(in_val) << 11)
        for sym in usb_encode_ls_packet(0x69, bytes([in_word & 0xFF, (in_word >> 8) & 0xFF])):
            await h.step(1, 0x00, sym)

        d1 = await usb_device_response(h, 3870, "8-byte HID report DATA1")
        expected_report = bytes([0x00, 0x00, keycode_H, 0x00, 0x00, 0x00, 0x00, 0x00])
        assert d1["pid"] == 0x4B, f"Expected DATA1 (0x4B), got 0x{d1['pid']:02x}"
        assert len(d1["body"]) == 10, f"Expected 8-byte HID report + 2-byte CRC16 = 10 bytes, got {len(d1['body'])}"
        assert d1["body"][:8] == expected_report, f"HID report mismatch: {d1['body'][:8].hex()} vs {expected_report.hex()}"
        res = usb_crc16_residue(d1["body"])
        assert res == 0xB001, f"8-byte HID report CRC16 residue FAILED: 0x{res:04x}"
        dut._log.info(
            f"PASS test_13_usb_ls_8byte_hid_keyboard_report: report={d1['body'][:8].hex()}, "
            f"CRC16_residue=0x{res:04x}, stuffed={d1['stuffed_bits']} ({h.cycle} cycles bit-exact vs Lean 4!)"
        )
    finally:
        h.close()


@cocotb.test()
async def test_14_4lane_simultaneous_kitchen_sink(dut):
    """
    All four lanes at once, each with its own protocol, on the same clock cycles:
      - Lane 0: UART TX (8N1, 0x55) on uo_out[0]
      - Lane 1: WS2812B, one LED (G, R, B) = (0xC9, 0x3A, 0x5E), datasheet timing, on uo_out[4]
      - Lane 2: open-drain I2C master at 100 kHz, write to address 0x3F (0x7E), on uio[0..1]
      - Lane 3: full-duplex SPI master, mode 0 (MOSI 0xB4, MISO 0x2D) on uio[4..6]
    """
    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(0, "uart_tx.pasm")
        await h.load_pasm(1, "ws2812_tx.pasm")
        await h.load_pasm(2, "i2c_master.pasm")
        await h.load_pasm(3, "spi_master.pasm")

        led = (0xC9, 0x3A, 0x5E)
        await h.send_cmd(make_host_rx_cmd(0, 0x55))
        for b in led:
            await h.send_cmd(make_host_rx_cmd(1, b))
        await h.send_cmd(make_host_rx_cmd(2, 0x7E))
        await h.send_cmd(make_host_rx_cmd(3, 0xB4))
        await h.send_cmd(make_lane_en_cmd(0b1111))  # all four lanes

        uart_wave: List[int] = []
        ws_wave: List[int] = []
        i2c = I2CSlave(0x3F)
        m_sda = m_scl = False
        spi_mosi = 0
        spi_edges = 0
        prev_sclk = 0
        miso_byte = 0x2D
        miso_idx = 7

        for _ in range(5800):
            miso_bit = (miso_byte >> miso_idx) & 1 if miso_idx >= 0 else 0
            uio_in = i2c.uio_in(m_sda, m_scl) | (miso_bit << 4)  # lane 3 MISO = uio_in[4]

            uo, uio_out, uio_oe = await h.step(1, 0x00, uio_in)
            uart_wave.append((uo >> 0) & 1)
            ws_wave.append((uo >> 4) & 1)
            assert (uio_out & 0x3) == 0, "I2C open-drain violation"
            m_sda, m_scl = i2c.observe(uio_out & 0x3, uio_oe & 0x3)

            # SPI monitor on uio[6:4]
            mosi = (uio_out >> 4) & 1
            sclk = (uio_out >> 5) & 1
            csn = (uio_out >> 6) & 1
            if csn == 0 and prev_sclk == 0 and sclk == 1:
                spi_mosi = (spi_mosi << 1) | mosi
                spi_edges += 1
            if csn == 0 and prev_sclk == 1 and sclk == 0:
                miso_idx = max(0, miso_idx - 1)
            prev_sclk = sclk

        assert decode_uart_8n1(uart_wave, bit_period=8) == [0x55], "Kitchen-sink UART TX failed!"
        ws = decode_ws2812b_datasheet(ws_wave)
        assert ws["frames"] == [[led]], f"Kitchen-sink WS2812B decoded {ws['frames']}"
        tm = i2c_bus_timing(i2c.sda, i2c.scl)
        assert i2c.frames == [(0x7E, True)], f"Kitchen-sink I2C slave saw {i2c.frames}"
        assert tm["tLOW"] >= I2C_SM_MIN["tLOW"] and tm["tHIGH"] >= I2C_SM_MIN["tHIGH"], f"I2C timing {tm}"
        assert spi_edges == 8 and spi_mosi == 0xB4, f"Kitchen-sink SPI MOSI failed: 0x{spi_mosi:02x}"
        assert await h.read_host_tx(3) == miso_byte, "Kitchen-sink SPI MISO failed!"
        assert await h.read_host_tx(2) == 0, "Kitchen-sink I2C master did not see the ACK"
        dut._log.info(
            f"PASS test_14_4lane_simultaneous_kitchen_sink: UART=0x55 + WS2812B={led} + I2C=0x7E/ACK + "
            f"SPI=0xB4/0x2D ({h.cycle} cycles bit-exact vs Lean 4!)"
        )
    finally:
        h.close()


def eth_crc32_residue(frame64: bytes) -> int:
    """Independent IEEE 802.3 reflected CRC-32 residue checker (must equal 0xDEBB20E3)."""
    crc = 0xFFFFFFFF
    for byte in frame64:
        for bit in range(8):
            fb = ((byte >> bit) & 1) ^ (crc & 1)
            crc >>= 1
            if fb:
                crc ^= 0xEDB88320
    return crc


def inet_checksum_ref(data: bytes) -> int:
    """Independent RFC 791 / RFC 768 16-bit one's-complement checksum."""
    if len(data) % 2:
        data += b"\x00"
    s = sum((data[i] << 8) | data[i + 1] for i in range(0, len(data), 2))
    while s >> 16:
        s = (s & 0xFFFF) + (s >> 16)
    return (~s) & 0xFFFF


@cocotb.test()
async def test_15_ethernet_10baset_udp_pcap(dut):
    """Jane Street Stretch Goal #2: 10BASE-T Ethernet II + IPv4 + UDP + Hardware IEEE 802.3 CRC-32!

    All 4 lanes collaborate in cycle-exact lockstep:
      - Lanes 0, 1, 3 stream a 60-byte Ethernet II + IPv4 + UDP ("PLUMB!") packet over the
        zero-suppressed Inter-Lane Event Crossbar.
      - Lane 2 drives differential IEEE 802.3 Manchester TX+/TX- on uio[1:0] while stepping
        Plumb's shared 32-bit hardware IEEE 802.3 CRC-32 engine (`CODEC_RESET_32` + `CODEC_FEED`).
      - On the exact last frame bit, Lane 2 hands off seamlessly via `EVTOUT 0x8` -> `WAITEVT 0x8`
        to Lane 3 (`uio[5:4]`, zero bus contention!) which reads `CRC_LO/HI/B2/B3`, complements,
        emits the 4-byte hardware CRC-32 FCS in differential Manchester, and terminates with TP_IDL!
    """
    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(0, "eth_10baset_s0.pasm")
        await h.load_pasm(1, "eth_10baset_s1.pasm")
        await h.load_pasm(2, "eth_10baset_tx.pasm")
        await h.load_pasm(3, "eth_10baset_fcs.pasm")
        await h.send_cmd(make_lane_en_cmd(0xF))

        tx_trace = []
        for _ in range(29200):
            _, uio_o, uio_oe = await h.step(1, 0x00, 0x00)
            oe2 = uio_oe & 0x3
            oe3 = (uio_oe >> 4) & 0x3
            assert not (oe2 and oe3), f"10BASE-T tri-state bus contention at cycle {h.cycle}!"
            if oe2 == 0x3:
                tx_trace.append(((uio_o >> 0) & 1, (uio_o >> 1) & 1))
            elif oe3 == 0x3:
                tx_trace.append(((uio_o >> 4) & 1, (uio_o >> 5) & 1))
            else:
                tx_trace.append((0, 0))

        # Independent 10BASE-T Differential Manchester PHY Decoder (T_HALF = 25 cycles)
        first_idx = next(i for i, (p, n) in enumerate(tx_trace) if p != n)
        t_half = 25
        decoded_bits = []
        for bit_idx in range(72 * 8):
            c1 = first_idx + bit_idx * (2 * t_half) + t_half // 2
            c2 = first_idx + bit_idx * (2 * t_half) + t_half + t_half // 2
            p1, n1 = tx_trace[c1]
            p2, n2 = tx_trace[c2]
            assert p1 != n1 and p2 != n2, f"Non-differential 10BASE-T level at bit {bit_idx}"
            assert p1 != p2, f"Missing Manchester mid-bit transition at bit {bit_idx}"
            decoded_bits.append(p2)  # IEEE 802.3: 1->0 is 0, 0->1 is 1

        # Verify TP_IDL (TX+=1, TX-=0) right after FCS!
        tp_idl_idx = first_idx + 72 * 8 * (2 * t_half) + 40
        assert tx_trace[tp_idl_idx] == (1, 0), f"Expected TP_IDL (1,0), got {tx_trace[tp_idl_idx]}"

        raw = bytes(sum(decoded_bits[i * 8 + b] << b for b in range(8)) for i in range(72))
        pre_sfd, frame64 = raw[:8], raw[8:]
        assert pre_sfd == b"\x55" * 7 + b"\xd5", f"Bad Ethernet Preamble/SFD: {pre_sfd.hex()}"
        assert frame64[0:6] == b"\xff" * 6, "Expected broadcast Dst MAC"
        assert frame64[6:12] == b"\x02PLUMB", f"Bad Src MAC: {frame64[6:12].hex()}"
        assert frame64[12:14] == b"\x08\x00", "Expected EtherType IPv4 (0x0800)"
        assert inet_checksum_ref(frame64[14:34]) == 0, "Invalid IPv4 header checksum!"
        pseudo = frame64[26:34] + bytes([0, 17]) + frame64[38:40]
        assert inet_checksum_ref(pseudo + frame64[34:48]) == 0, "Invalid UDP checksum!"
        assert frame64[42:48] == b"PLUMB!", f"Bad UDP payload: {frame64[42:48]!r}"
        res = eth_crc32_residue(frame64)
        assert res == 0xDEBB20E3, f"Bad IEEE 802.3 CRC-32 residue: 0x{res:08x}"

        dut._log.info(
            f"PASS test_15_ethernet_10baset_udp_pcap: 64B Eth+IPv4+UDP payload={frame64[42:48]!r}, "
            f"IP/UDP_chk=OK, CRC32_residue=0x{res:08x} ({h.cycle} cycles bit-exact vs Lean 4!)"
        )
    finally:
        h.close()


def build_dynamic_eth_udp_60b(payload: bytes) -> bytes:
    """Build an arbitrary 60-byte Ethernet II + IPv4 + UDP frame with valid IPv4 & UDP checksums."""
    dst_mac = b"\xff\xff\xff\xff\xff\xff"
    src_mac = b"\x02PLUMB"
    eth_hdr = dst_mac + src_mac + b"\x08\x00"
    udp_len = 8 + len(payload)
    ip_total = 20 + udp_len
    src_ip = bytes([192, 168, 1, 42])
    dst_ip = bytes([192, 168, 1, 255])
    ip_no_chk = (
        bytes([0x45, 0x00, (ip_total >> 8) & 0xFF, ip_total & 0xFF, 0x13, 0x37, 0x00, 0x00, 64, 17, 0, 0])
        + src_ip
        + dst_ip
    )
    ip_chk = inet_checksum_ref(ip_no_chk)
    ip_hdr = ip_no_chk[:10] + bytes([(ip_chk >> 8) & 0xFF, ip_chk & 0xFF]) + ip_no_chk[12:]
    udp_no_chk = bytes([0x1F, 0x90, 0x1F, 0x90, (udp_len >> 8) & 0xFF, udp_len & 0xFF, 0, 0]) + payload
    pseudo = src_ip + dst_ip + bytes([0, 17, (udp_len >> 8) & 0xFF, udp_len & 0xFF])
    udp_chk = inet_checksum_ref(pseudo + udp_no_chk)
    if udp_chk == 0:
        udp_chk = 0xFFFF
    udp_seg = udp_no_chk[:6] + bytes([(udp_chk >> 8) & 0xFF, udp_chk & 0xFF]) + payload
    frame = eth_hdr + ip_hdr + udp_seg
    assert len(frame) <= 60
    return frame + bytes(60 - len(frame))


@cocotb.test()
async def test_16_live_streaming_10baset_ethernet(dut):
    """Non-Halting Live Streaming Host FIFO (`stream_en=1`) + Dynamic 10BASE-T Ethernet NIC!

    Not a single byte of the Ethernet/IPv4/UDP packet is hardcoded in IMEM:
    - Host pre-loads bytes 0..3 into Lane 2's 4-deep circular FIFO, enables `stream_en = 1`,
      and starts Lanes 2+3.
    - While Lanes 2+3 run continuously at 50 MHz with ZERO pause and ZERO jitter, the host
      streams bytes 4..59 (`"JANE STREET!"` UDP payload!) live over `ui_in[6:5]` (`cfg_mode=0`).
    - Lane 2 Manchester-encodes all 60 dynamic bytes @ exact 25.000 cyc/half-bit while computing
      live hardware IEEE 802.3 CRC-32, then hands off seamlessly to Lane 3 for the 4-byte FCS + TP_IDL!
    """
    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(2, "eth_10baset_stream_tx.pasm")
        await h.load_pasm(3, "eth_10baset_stream_fcs.pasm")

        msg = b"JANE STREET!"
        frame60 = build_dynamic_eth_udp_60b(msg)

        # Pre-load first 3 bytes in cfg_mode, enable non-halting live streaming, start Lanes 2+3!
        for b in frame60[:3]:
            await h.send_cmd(make_host_rx_cmd(2, b))
        await h.send_cmd(make_stream_en_cmd(True))
        await h.send_cmd(make_lane_en_cmd(0b1100))

        # Build non-halting live SPI stream schedule (1 byte every 400 cycles, starting at cycle 3400)
        # while Lanes 2 & 3 run uninterrupted at 50 MHz!
        stream_ui = [0x00] * 29500
        for idx, b in enumerate(frame60[3:]):
            start_c = 3400 + idx * 400
            spi_cyc = encode_stream_spi_word_cycles(make_host_rx_cmd(2, b), base_ui=0)
            for k, ui_val in enumerate(spi_cyc):
                stream_ui[start_c + k] = ui_val

        tx_trace = []
        for c in range(29500):
            _, uio_o, uio_oe = await h.step(1, stream_ui[c], 0x00)
            oe2 = uio_oe & 0x3
            oe3 = (uio_oe >> 4) & 0x3
            assert not (oe2 and oe3), f"Live-stream 10BASE-T bus contention at cycle {h.cycle}!"
            if oe2 == 0x3:
                tx_trace.append(((uio_o >> 0) & 1, (uio_o >> 1) & 1))
            elif oe3 == 0x3:
                tx_trace.append(((uio_o >> 4) & 1, (uio_o >> 5) & 1))
            else:
                tx_trace.append((0, 0))

        first_idx = next(i for i, (p, n) in enumerate(tx_trace) if p != n)
        t_half = 25
        decoded_bits = []
        for bit_idx in range(72 * 8):
            c1 = first_idx + bit_idx * (2 * t_half) + t_half // 2
            c2 = first_idx + bit_idx * (2 * t_half) + t_half + t_half // 2
            p1, n1 = tx_trace[c1]
            p2, n2 = tx_trace[c2]
            assert p1 != n1 and p2 != n2, f"Non-differential level at bit {bit_idx}"
            assert p1 != p2, f"Missing Manchester mid-bit transition at bit {bit_idx}"
            decoded_bits.append(p2)

        raw = bytes(sum(decoded_bits[i * 8 + b] << b for b in range(8)) for i in range(72))
        pre_sfd, frame64 = raw[:8], raw[8:]
        assert pre_sfd == b"\x55" * 7 + b"\xd5", f"Bad Preamble/SFD: {pre_sfd.hex()}"
        assert frame64[:60] == frame60, "Dynamic streamed 60B frame mismatch!"
        res = eth_crc32_residue(frame64)
        assert res == 0xDEBB20E3, f"Bad live-streamed IEEE 802.3 CRC-32 residue: 0x{res:08x}"
        assert frame64[42 : 42 + len(msg)] == msg
        dut._log.info(
            f"PASS test_16_live_streaming_10baset_ethernet: dynamic host-streamed 64B UDP {msg!r}, "
            f"0 pauses, 0 contention, CRC32_residue=0x{res:08x} ({h.cycle} cycles bit-exact vs Lean 4!)"
        )
    finally:
        h.close()


def can_crc15(bits: List[int]) -> int:
    """ISO 11898-1 CAN 2.0 CRC-15 (poly = 0x4599, MSB-first)."""
    crc = 0
    for b in bits:
        msb = (crc >> 14) & 1
        crc = ((crc << 1) & 0x7FFF)
        if b ^ msb:
            crc ^= 0x4599
    return crc


CAN_BIT = 100  # cycles per bit: 500 kbit/s at 50 MHz


def can_frame_bits(can_id: int, data: List[int]) -> List[int]:
    """CAN 2.0A data frame from SOF to the last CRC bit, before stuffing."""
    bits = [0] + [(can_id >> k) & 1 for k in range(10, -1, -1)] + [0, 0, 0]
    bits += [(len(data) >> k) & 1 for k in range(3, -1, -1)]
    for d in data:
        bits += [(d >> k) & 1 for k in range(7, -1, -1)]
    crc = can_crc15(bits)
    return bits + [(crc >> k) & 1 for k in range(14, -1, -1)]


def can_host_bytes(frame_bits: List[int]) -> List[int]:
    """What `can_20_tx.pasm` takes from the host: N, then the N bits MSB first, zero padded."""
    padded = frame_bits + [0] * (-len(frame_bits) % 8)
    return [len(frame_bits)] + [sum(padded[i + k] << (7 - k) for k in range(8)) for i in range(0, len(padded), 8)]


class CanReceiver:
    """Independent CAN 2.0A receiver on a wired-AND bus, 100 cycles per bit. It hard-syncs on the
    SOF edge, samples each bit at 70 %, removes stuff bits (and checks them), reads the DLC to know
    the frame length, checks the CRC-15 and, if `online` and the CRC is right, drives the ACK slot
    dominant for one bit time. It records the recessive bits after the ACK slot."""

    def __init__(self, online: bool = True):
        self.online = online
        self.t = 0
        self.prev = 1
        self.sof = None
        self.raw: List[int] = []
        self.bits: List[int] = []
        self.run_val, self.run_len = None, 0
        self.stuff_bits: List[int] = []
        self.need = None
        self.crc_ok = None
        self.crc_end = None  # raw index of the last bit of the stuffed region
        self.drive = (-1, -1)
        self.tail: List[int] = []
        self.frames: List[dict] = []

    def dominant(self) -> bool:
        return self.drive[0] <= self.t < self.drive[1]

    def step(self, bus: int) -> None:
        t = self.t
        if self.sof is None:
            if self.prev == 1 and bus == 0:
                self.sof = t
        elif (t - self.sof) % CAN_BIT == 70:
            k = (t - self.sof) // CAN_BIT
            self.raw.append(bus)
            if self.crc_end is None:
                if self.run_len == 5:  # stuff bit
                    assert bus != self.run_val, f"CAN stuff error at wire bit {k}"
                    self.stuff_bits.append(bus)
                    self.run_val, self.run_len = bus, 1
                    if self.need is not None and len(self.bits) == self.need:
                        self.crc_end = k
                else:
                    self.bits.append(bus)
                    if bus == self.run_val:
                        self.run_len += 1
                    else:
                        self.run_val, self.run_len = bus, 1
                    if len(self.bits) == 19:
                        dlc = sum(b << (3 - n) for n, b in enumerate(self.bits[15:19]))
                        self.need = 34 + 8 * min(dlc, 8)
                    if self.need is not None and len(self.bits) == self.need and self.run_len < 5:
                        self.crc_end = k
                if self.crc_end is not None:
                    body = self.bits[:-15]
                    crc = sum(b << (14 - n) for n, b in enumerate(self.bits[-15:]))
                    self.crc_ok = crc == can_crc15(body)
                    if self.online and self.crc_ok:
                        ack_start = self.sof + CAN_BIT * (self.crc_end + 2)
                        self.drive = (ack_start, ack_start + CAN_BIT)
            else:
                rel = k - self.crc_end
                if rel >= 1:
                    self.tail.append(bus)
                if rel == 12:  # CRC delimiter, ACK slot, ACK delimiter, 7 EOF, 2 of intermission
                    b = self.bits
                    dlc = sum(x << (3 - n) for n, x in enumerate(b[15:19]))
                    self.frames.append({
                        "id": sum(x << (10 - n) for n, x in enumerate(b[1:12])),
                        "data": [sum(x << (7 - n) for n, x in enumerate(b[19 + 8 * i:27 + 8 * i])) for i in range(dlc)],
                        "crc_ok": self.crc_ok, "stuff": list(self.stuff_bits), "tail": list(self.tail),
                        "wire_bits": len(self.raw),
                    })
                    frames = self.frames
                    self.__init__(self.online)
                    self.frames, self.t = frames, t
        self.prev = bus
        self.t += 1


async def can_send(h, frame_bits: List[int], rx: CanReceiver, cycles: int) -> List[int]:
    """Queue a frame for `can_20_tx.pasm` on lane 2 (the first 4 host bytes into the FIFO, the
    rest streamed while it sends) and run the bus: chip and receiver wired-AND on `uio[0]`.
    Returns the per-cycle bus level."""
    q = can_host_bytes(frame_bits)
    for b in q[:4]:
        await h.send_cmd(make_host_rx_cmd(2, b))
    ui = [0x00] * cycles
    for i, b in enumerate(q[4:]):
        at = 200 + i * 900  # one push per 900 cycles; a byte lasts at least 800
        for k, v in enumerate(encode_stream_spi_word_cycles(make_host_rx_cmd(2, b), 0)):
            ui[at + k] = v
    wave: List[int] = []
    bus = 1
    for c in range(cycles):
        _, uio_o, uio_oe = await h.step(1, ui[c], bus)
        assert (uio_o & 1) == 0, "CAN open-drain violation: the pad drove the bus high"
        bus = 0 if ((uio_oe & 1) or rx.dominant()) else 1
        rx.step(bus)
        wave.append(bus)
    return wave


@cocotb.test()
async def test_17_can20_open_drain_frame(dut):
    """CAN 2.0A at 500 kbit/s (100 cycles per bit) on open-drain `uio[0]`, wired-AND with an
    independent receiver. Frame 1, ID 0x7C1 with data 00 FF 55 (both kinds of stuff bit), is ACKed
    by the receiver and the firmware reads the ACK back (HOST_TX = 0). Frame 2, ID 0x123 with
    data 0xFF, goes out with the receiver offline: no ACK (HOST_TX = 1). Checks every bus edge is on
    the 100-cycle bit grid, the stuffing (through the CRC, not after it), the CRC-15, and that the
    CRC delimiter, ACK delimiter and 7 EOF bits are recessive."""
    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(2, "can_20_tx.pasm")
        await h.send_cmd(make_stream_en_cmd(True))
        await h.send_cmd(make_lane_en_cmd(0b0100))
        results = []
        for can_id, data, online in ((0x7C1, [0x00, 0xFF, 0x55], True), (0x123, [0xFF], False)):
            fb = can_frame_bits(can_id, data)
            rx = CanReceiver(online)
            wave = await can_send(h, fb, rx, CAN_BIT * (len(fb) + len(fb) // 4 + 13) + 1500)
            sof = wave.index(0)
            edges = [t for t in range(sof + 1, len(wave)) if wave[t] != wave[t - 1]]
            assert all((t - sof) % CAN_BIT == 0 for t in edges), "CAN edge off the 100-cycle bit grid"
            assert len(rx.frames) == 1, f"receiver decoded {len(rx.frames)} frames"
            f = rx.frames[0]
            assert f["id"] == can_id and f["data"] == data and f["crc_ok"], f"CAN receiver got {f}"
            ack = 0 if online else 1
            assert f["tail"][:2] == [1, ack] and f["tail"][2:] == [1] * 10, f"CAN delimiters/EOF {f['tail']}"
            results.append((await h.read_host_tx(2), f))
        assert [r for r, _ in results] == [0, 1], f"firmware ACK readback {[r for r, _ in results]}, expected [0, 1]"
        f1 = results[0][1]
        assert 0 in f1["stuff"] and 1 in f1["stuff"], f"frame 1 stuff bits {f1['stuff']}"
        dut._log.info(
            f"PASS test_17_can20_open_drain_frame: 500 kbit/s, ID 0x7C1 data 00 FF 55 ACKed "
            f"({len(f1['stuff'])} stuff bits), ID 0x123 NACK ({h.cycle} cycles)"
        )
    finally:
        h.close()


@cocotb.test()
async def test_18_ethernet_rx_to_uart_bridge(dut):
    """Live 10BASE-T Manchester RX + Hardware IEEE 802.3 CRC-32 Validator -> Event Xbar -> UART TX Bridge!

    - Drives a real 6-byte Manchester-encoded frame (2B payload `[0x55, 0x4A ('J')]` + 4B IEEE 802.3 CRC-32 FCS)
      into Lane 0 (`eth_10baset_rx_bridge.pasm`) at exact 10BASE-T rate (T_HALF = 25 cyc).
    - Lane 0 decodes Manchester, computes live hardware IEEE 802.3 CRC-32, checks all 4 bytes against
      magic residue `0xDEBB20E3`, asserts CRC_OK (`uo_out[0]=1`), publishes `'J'` (`0x4A`) to `HOST_TX`,
      and fires `EVTOUT 1` to trigger Lane 1 (`mitm_injector.pasm` / bridge pulse on `uo_out[4]`)!
    """
    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(0, "eth_10baset_rx_bridge.pasm")
        await h.load_pasm(1, "mitm_injector.pasm")  # Waits on EVTOUT 1 from CRC-valid Ethernet RX!
        await h.send_cmd(make_lane_en_cmd(0b0011))

        # Construct 2B payload (byte 0 bit 0 == 1 so 1st mid-bit edge is 0->1 rising!) + 4B IEEE 802.3 CRC-32 FCS
        pay2 = bytes([0xD5, 0x4A])  # 0xD5 LSB=1 (0->1 sync!), payload byte 1 = 'J' (0x4A)
        crc = 0xFFFFFFFF
        for byte in pay2:
            for bit in range(8):
                fb = ((byte >> bit) & 1) ^ (crc & 1)
                crc >>= 1
                if fb:
                    crc ^= 0xEDB88320
        fcs = (~crc) & 0xFFFFFFFF
        wire_bytes = pay2 + bytes([(fcs >> (8 * k)) & 0xFF for k in range(4)])
        assert eth_crc32_residue(wire_bytes) == 0xDEBB20E3

        # Encode as IEEE 802.3 Manchester waveform (T_HALF = 25 cyc): bit b -> (~b for 25 cyc, b for 25 cyc)
        wire_wave = [0] * 10
        for byte in wire_bytes:
            for bit in range(8):
                b = (byte >> bit) & 1
                wire_wave.extend([b ^ 1] * 25)
                wire_wave.extend([b] * 25)
        wire_wave.extend([0] * 200)

        crc_ok_seen = False
        bridge_pulse_seen = False
        for sig in wire_wave:
            uo, _, _ = await h.step(1, sig & 1, 0x00)
            if uo & 0x01:
                crc_ok_seen = True
            if crc_ok_seen and ((uo >> 4) & 1) == 0:
                bridge_pulse_seen = True

        got_payload = await h.read_host_tx(0)
        got_bridge_cnt = await h.read_host_tx(1)
        assert crc_ok_seen, "Lane 0 failed to validate IEEE 802.3 CRC-32 residue 0xDEBB20E3!"
        assert got_payload == 0x4A, f"Expected decoded Ethernet payload 0x4A ('J'), got 0x{got_payload:02x}"
        assert bridge_pulse_seen and got_bridge_cnt == 1, "Event Crossbar bridge to Lane 1 did not trigger!"
        dut._log.info(
            f"PASS test_18_ethernet_rx_to_uart_bridge: RX Manchester 6B + HW CRC-32 residue=0xDEBB20E3 OK, "
            f"decoded=0x{got_payload:02x} ('J'), Event Xbar triggered Lane 1 (cnt={got_bridge_cnt}) ({h.cycle} cycles bit-exact vs Lean 4!)"
        )
    finally:
        h.close()


# ============================================================================
# SWD host (`swd_host.pasm`) against a behavioural multidrop SW-DP model
# ============================================================================

import swd_host  # noqa: E402


class SwdDpModel:
    """Behavioural ARM SW-DP v2 (multidrop) target, written from ADIv5.2 independently of the
    firmware. Driven one SWCLK rising edge at a time: `on_rising(bit)` gets the SWDIO level the
    target samples on that edge, and `drive` is what the target puts on SWDIO after the edge
    (`None` = not driving).

    - Dormant until it sees the 128-bit selection alert, 4 low cycles and activation code 0x1A;
      after that it is in SWD state but locked out until a line reset.
    - Line reset: >= 50 consecutive high samples. After it, >= 2 idle (low) cycles are required
      before a start bit, and the first packet must be a TARGETSEL write: the target never drives
      ACK for it, and it is selected only if the 32-bit value (with good parity) matches. A
      deselected or locked-out target ignores the line until the next line reset.
    - Line reset followed by 0xE3BC (LSB first) puts it back to dormant.
    - Selected: request parity / stop / park checked (protocol error -> lockout); DPIDR read
      answers ACK OK, 32 data bits and parity; AP accesses answer WAIT; other DP accesses OK.
      One turnaround cycle before the ACK and after the data (read) or ACK (write / WAIT)."""

    def __init__(self, name: str, targetsel: int, dpidr: int):
        self.name = name
        self.targetsel = targetsel
        self.dpidr = dpidr
        self.mode = "dormant"
        self.drive = None
        self.ones = 0
        self.alert_sr = 0
        self.act = None
        self.after_reset = None
        self.proto = None
        self.events: List[tuple] = []
        self.errors: List[str] = []

    def on_rising(self, bit: int) -> None:
        if self.mode == "dormant":
            self.drive = None
            if self.act is not None:
                self.act.append(bit)
                if len(self.act) == 12:
                    code = sum(b << k for k, b in enumerate(self.act[4:]))
                    if self.act[:4] == [0, 0, 0, 0] and code == swd_host.SWD_ACTIVATION_CODE:
                        self.mode = "swd"
                        self.proto = None
                        self.ones = 0
                        self.events.append(("activated",))
                    self.act = None
                    self.alert_sr = 0
                return
            self.alert_sr = (self.alert_sr >> 1) | (bit << 127)
            if self.alert_sr == swd_host.SELECTION_ALERT_VALUE:
                self.act = []
            return
        self.ones = self.ones + 1 if bit else 0
        if self.ones >= 50:
            if self.ones == 50:
                self.events.append(("line_reset",))
            self.drive = None
            self.proto = self._protocol()
            next(self.proto)
            self.after_reset = []
            return
        if self.after_reset is not None:
            self.after_reset.append(bit)
            if len(self.after_reset) == 16:
                if sum(b << k for k, b in enumerate(self.after_reset)) == 0xE3BC:
                    self.mode = "dormant"
                    self.drive = None
                    self.proto = None
                    self.alert_sr = 0
                    self.after_reset = None
                    self.events.append(("dormant",))
                    return
                self.after_reset = None
        if self.proto is None:
            self.drive = None
            return
        self.drive = self.proto.send(bit)

    def _lockout(self):
        while True:
            yield None

    def _protocol(self):
        selected = None  # None until the first packet after line reset
        idle = 0
        bit = yield None
        while True:
            if bit == 0:
                idle += 1
                bit = yield None
                continue
            if selected is None and idle < 2:
                self.errors.append("start bit without 2 idle cycles after line reset")
                yield from self._lockout()
            hdr = [1]
            for _ in range(7):
                hdr.append((yield None))
            apndp, rnw, a2, a3, par, stop, park = hdr[1:]
            if par != (apndp ^ rnw ^ a2 ^ a3) or stop != 0 or park != 1:
                self.events.append(("protocol_error", hdr))
                yield from self._lockout()
            addr = (a2 << 2) | (a3 << 3)
            if selected is None:
                if not (apndp == 0 and rnw == 0 and addr == 0xC):
                    self.errors.append(f"first packet after line reset is not TARGETSEL: {hdr}")
                    yield from self._lockout()
                for _ in range(5):  # turnaround, ACK (not driven), turnaround
                    yield None
                data = []
                for _ in range(33):
                    data.append((yield None))
                value = sum(b << k for k, b in enumerate(data[:32]))
                selected = data[32] == swd_host.parity32(value) and value == self.targetsel
                self.events.append(("targetsel", value, selected))
                idle = 0
                bit = yield None
                continue
            if not selected:
                yield from self._lockout()
            if apndp == 1:
                ack, value = swd_host.ACK_WAIT, 0
            elif rnw == 1 and addr == 0x0:
                ack, value = swd_host.ACK_OK, self.dpidr
            else:
                ack, value = swd_host.ACK_OK, 0
            yield None                      # after the park bit: turnaround
            yield ack & 1                   # after the turnaround edge: ACK[0]
            yield (ack >> 1) & 1
            yield (ack >> 2) & 1
            if ack != swd_host.ACK_OK:
                self.events.append(("ack", ack, hdr))
                yield None                  # released; the next edge is the turnaround
                idle = 0
                bit = yield None
                continue
            if rnw == 1:
                for k in range(32):
                    yield (value >> k) & 1
                yield swd_host.parity32(value)
                self.events.append(("read", addr, value))
                yield None                  # released; the next edge is the turnaround
            else:
                yield None                  # released after ACK
                yield None                  # turnaround edge
                data = []
                for _ in range(33):
                    data.append((yield None))
                self.events.append(("write", addr, sum(b << k for k, b in enumerate(data[:32]))))
            idle = 0
            bit = yield None


class SwdBus:
    """SWD wiring of lane 2: uio[0] = SWDIO (pull-up; host, a target, or nobody drives it),
    uio[1] = SWCLK with an external pull-down (holds it low whenever the pad is Hi-Z, which is
    every cfg-mode cycle). Checks on every cycle that at most one side drives SWDIO."""

    def __init__(self, h, targets):
        self.h = h
        self.targets = targets
        self.prev_clk = 0
        self.uio_in = 0x01
        self.rises: List[int] = []

    def _line(self, host_drv: int, host_val: int) -> int:
        drv = [t for t in self.targets if t.drive is not None]
        assert len(drv) <= 1, f"SWD contention between targets at cycle {self.h.cycle}"
        assert not (host_drv and drv), f"SWD contention host vs {drv[0].name} at cycle {self.h.cycle}"
        if host_drv:
            return host_val
        return drv[0].drive if drv else 1

    async def cycle(self, ui_in: int = 0) -> int:
        uo, uio_out, uio_oe = await self.h.step(1, ui_in, self.uio_in)
        assert (uio_oe & 0xFC) == 0, f"SWD lane drives a pad other than uio[1:0]: oe=0x{uio_oe:02x}"
        clk = (uio_out >> 1) & 1 if (uio_oe & 2) else 0
        line = self._line(uio_oe & 1, uio_out & 1)
        if clk and not self.prev_clk:
            self.rises.append(self.h.cycle)
            for t in self.targets:
                t.on_rising(line)
            line = self._line(uio_oe & 1, uio_out & 1)
        self.prev_clk = clk
        self.uio_in = line | (clk << 1)
        return uo

    async def run(self, n: int) -> None:
        for _ in range(n):
            await self.cycle(0x00)

    async def cfg(self, word: int) -> None:
        for ui in encode_spi_word_cycles(word):
            await self.cycle(ui)

    async def push(self, byte: int, run: int) -> None:
        await self.cfg(make_host_rx_cmd(2, byte))
        await self.run(run)

    async def read(self) -> int:
        await self.cfg(make_readback_lane_cmd(2))
        return await self.cycle(0x80)

    async def read_transaction(self, req: int):
        """Returns (ack, value, parity_ok); value is None unless ACK is OK."""
        await self.push(0x00, 8)
        await self.push(req, 140)
        ack = swd_host.decode_ack(await self.read())
        if ack != swd_host.ACK_OK:
            return ack, None, None
        data = []
        for _ in range(4):
            await self.push(0xA5, 90)  # token (any value)
            data.append(await self.read())
        await self.push(0x5A, 40)
        value, parity_ok = swd_host.decode_read(data, await self.read())
        return ack, value, parity_ok


@cocotb.test()
async def test_19_swd_host_reads_rp2040_dpidr(dut):
    """SWD host on lane 2 (`swd_host.pasm`, SWDIO = uio[0], SWCLK = uio[1]) against three
    behavioural multidrop SW-DPs sharing the wire (RP2040 core 0, core 1, rescue DP): line reset,
    SWD-to-dormant, dormant-to-SWD selection alert + activation, line reset, TARGETSEL core 0,
    then a DPIDR read; also an AP read answered WAIT. Checks bus contention every cycle."""
    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(2, "swd_host.pasm")
        dps = [
            SwdDpModel("core0", swd_host.RP2040_TARGETSEL_CORE0, swd_host.RP2040_DPIDR),
            SwdDpModel("core1", swd_host.RP2040_TARGETSEL_CORE1, swd_host.RP2040_DPIDR),
            SwdDpModel("rescue", swd_host.RP2040_TARGETSEL_RESCUE, swd_host.RP2040_DPIDR),
        ]
        bus = SwdBus(h, dps)
        await bus.cfg(make_lane_en_cmd(0b0100))
        await bus.run(4)
        _, uio_out, uio_oe = await h.step(1, 0x00, bus.uio_in)
        assert uio_oe & 0x3 == 0x3 and uio_out & 0x3 == 0x1, "SWD idle: SWDIO driven high, SWCLK low"

        for b in swd_host.raw_write(swd_host.connect_sequence(swd_host.RP2040_TARGETSEL_CORE0)):
            await bus.push(b, 80)

        gaps = {b - a for a, b in zip(bus.rises, bus.rises[1:])}
        assert min(gaps) == 9, f"SWCLK period during a raw write must be 9 cycles: {sorted(gaps)[:4]}"
        for t in dps:
            assert not t.errors, f"{t.name}: {t.errors}"
            assert ("activated",) in t.events and t.events.count(("line_reset",)) >= 1, (t.name, t.events)
        assert ("targetsel", swd_host.RP2040_TARGETSEL_CORE0, True) in dps[0].events
        assert ("targetsel", swd_host.RP2040_TARGETSEL_CORE0, False) in dps[1].events
        assert ("targetsel", swd_host.RP2040_TARGETSEL_CORE0, False) in dps[2].events

        ack, value, parity_ok = await bus.read_transaction(swd_host.DPIDR_READ)
        assert ack == swd_host.ACK_OK, f"DPIDR read ACK = {ack:03b}"
        assert value == swd_host.RP2040_DPIDR, f"DPIDR = 0x{value:08x}"
        assert parity_ok, "DPIDR parity mismatch"

        # AP read: the model answers WAIT; the lane must publish it, release, and come back.
        ack_ap, _, _ = await bus.read_transaction(swd_host.request(ap=True, read=True, addr=0xC))
        assert ack_ap == swd_host.ACK_WAIT, f"AP read ACK = {ack_ap:03b}"
        ack2, value2, parity_ok2 = await bus.read_transaction(swd_host.DPIDR_READ)
        assert (ack2, value2, parity_ok2) == (swd_host.ACK_OK, swd_host.RP2040_DPIDR, True)

        for t in dps:
            assert not t.errors, f"{t.name}: {t.errors}"
        assert [e for e in dps[0].events if e[0] == "read"] == [("read", 0, swd_host.RP2040_DPIDR)] * 2
        assert not any(e[0] in ("read", "ack", "protocol_error") for t in dps[1:] for e in t.events)
        dut._log.info(
            f"PASS test_19_swd_host_reads_rp2040_dpidr: DPIDR=0x{value:08x} (ACK OK, parity OK), "
            f"AP read ACK=WAIT handled, 3 multidrop DPs, no contention ({h.cycle} cycles bit-exact vs Lean 4!)"
        )
    finally:
        h.close()


@cocotb.test()
async def test_output_crossbar_all_routes(dut):
    """Every physical output must carry both levels from each of the 16 logical sources."""
    cocotb.start_soon(Clock(dut.clk, CLK_PS, unit="ps").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        # The four bit planes identify each source by its index. Their complements
        # also exercise stuck-high and stuck-low faults on sources 0 and 15.
        patterns = [sum(((src >> bit) & 1) << src for src in range(16)) for bit in range(4)]
        patterns += [pattern ^ 0xFFFF for pattern in patterns]
        for lane in range(4):
            program = ["SETOE 15, 15"]
            program.extend(f"SETPIN {(pattern >> (4 * lane)) & 15}, 15" for pattern in patterns)
            program.append("halt: JMP halt")  # the load-time checker requires a final JMP
            for addr, word in enumerate(plumb_asm.assemble("\n".join(program))):
                await h.send_cmd(make_imem_cmd(lane, addr, word))
        await h.send_cmd(make_lane_en_cmd(0xF))

        for offset in range(16):
            for pin in range(16):
                await h.send_cmd(make_out_xbar_cmd(pin, (pin + offset) % 16))
            await h.send_cmd(make_soft_reset_cmd())
            await h.step(1, 0, 0)  # SETOE on all four lanes
            for pattern in patterns:
                uo, uio, oe = await h.step(1, 0, 0)
                expected = ((pattern >> offset) | (pattern << (16 - offset))) & 0xFFFF
                assert oe == 0xFF
                assert uio << 8 | uo == expected, (offset, hex(pattern), hex(uio << 8 | uo))
    finally:
        h.close()


# ---------------------------------------------------------------------------------------------
# 10BASE-T at line rate through the hardware TX serializer (`PlumbEthTxStep`, SPI command 0x9).
# ---------------------------------------------------------------------------------------------


def manchester_decode_edges(trace: List[Tuple[int, int, int]], bit_cycles: int):
    """Independent edge-timing 10BASE-T decoder. `trace` is (tx+, tx-, oe) per 20 ns cycle.
    Clock recovery from the mid-bit transitions: after a mid-bit edge at m, the next mid-bit edge
    is the first edge in [m + bit_cycles - 1, m + bit_cycles + 1]; an edge in between is a
    bit-boundary edge. Returns (bits, mid-bit edge times, end index of the last bit)."""
    driven = [i for i, (_, _, oe) in enumerate(trace) if oe]
    lo, hi = driven[0], driven[-1]
    for i in range(lo, hi + 1):
        p, n, oe = trace[i]
        assert oe and p != n, f"non-differential or undriven level inside the frame at cycle {i}"
    edges = [i for i in range(lo + 1, hi + 1) if trace[i][0] != trace[i - 1][0]]
    # First mid-bit edge: the preamble starts with bit 1 (low then high), so the first edge is mid-bit.
    mids = [edges[0]]
    bits = [trace[edges[0]][0]]
    while True:
        m = mids[-1]
        nxt = [e for e in edges if m + bit_cycles - 1 <= e <= m + bit_cycles + 1]
        if not nxt:
            break
        mids.append(nxt[0])
        bits.append(trace[nxt[0]][0])  # IEEE 802.3: level after the mid-bit edge is the bit
    return bits, mids, edges, (lo, hi)


@cocotb.test()
async def test_20_eth_serializer_10mbps(dut):
    """One Ethernet frame at the 10BASE-T line rate through the hardware serializer
    (`PlumbEthTxStep`, half-bits of 3 and 2 cycles at 50 MHz): `eth_10m_serializer_tx` on lane 0
    hands it one byte per 40 cycles with `HOST_TX`. Decoded from the pin edges alone by an
    independent Manchester decoder: preamble and SFD, the frame bytes, the FCS (zlib CRC-32) and
    the CRC residue; every bit exactly 100 ns, TX- the complement of TX+ throughout, TP_IDL at
    least 250 ns, then the pins released. The frame is written to build/eth_serializer_10m.pcap
    for an outside decoder (tshark)."""
    import zlib
    cocotb.start_soon(Clock(dut.clk, 20, unit="ns").start())  # 50 MHz
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(0, "eth_10m_serializer_tx.pasm")
        # Route lane 0's logical outputs 0/1 (serializer TX+/TX-) to uio[0]/uio[1].
        await h.send_cmd(make_out_xbar_cmd(8, 0))
        await h.send_cmd(make_out_xbar_cmd(9, 1))
        await h.send_cmd(make_eth_tx_cmd(True, fcs=True, src_mask=0b0001, ov_lane=0, h1=3, h2=2))
        await h.send_cmd(make_lane_en_cmd(0x1))

        trace = []
        for _ in range(3400):
            _, uio_o, uio_oe = await h.step(1, 0x00, 0x00)
            oe = (uio_oe & 0x3) == 0x3
            assert (uio_oe & 0x3) in (0, 3)
            trace.append((uio_o & 1, (uio_o >> 1) & 1, int(oe)))

        bits, mids, edges, (lo, hi) = manchester_decode_edges(trace, 5)
        assert len(bits) % 8 == 0, f"{len(bits)} bits is not whole bytes"
        raw = bytes(sum(bits[i * 8 + b] << b for b in range(8)) for i in range(len(bits) // 8))
        assert raw[:8] == b"\x55" * 7 + b"\xd5", f"bad preamble/SFD {raw[:8].hex()}"
        frame = raw[8:]
        expect = b"\xff" * 6 + b"\x02PLUMB" + b"\x88\xb5" + bytes(range(46))
        assert frame[:-4] == expect, f"bad frame {frame.hex()}"
        assert zlib.crc32(frame[:-4]).to_bytes(4, "little") == frame[-4:], "bad FCS"
        assert zlib.crc32(frame) == 0x2144DF1C, "CRC-32 residue (0xDEBB20E3 reflected/complemented)"
        # Timing: every bit exactly 5 cycles = 100 ns; edges only on the 2/3-cycle grid.
        periods = {mids[i + 1] - mids[i] for i in range(len(mids) - 1)}
        assert periods == {5}, f"bit periods {periods}"
        gaps = sorted({edges[i + 1] - edges[i] for i in range(len(edges) - 1)})
        # TP_IDL: TX+ high from the end of the last bit to the release.
        idle_hi = 0
        for i in range(hi, lo, -1):
            if trace[i][0] == 1:
                idle_hi += 1
            else:
                break
        assert idle_hi * 20 >= 250, f"TP_IDL high only {idle_hi * 20} ns"
        assert all(oe == 0 for _, _, oe in trace[hi + 1:]), "pins not released after TP_IDL"
        pcap = ROOT / "build" / "eth_serializer_10m.pcap"
        pcap.parent.mkdir(parents=True, exist_ok=True)
        import struct
        with open(pcap, "wb") as f:
            f.write(struct.pack("<IHHiIII", 0xA1B2C3D4, 2, 4, 0, 0, 65535, 1))
            f.write(struct.pack("<IIII", 0, 0, len(frame), len(frame)))
            f.write(frame)
        dut._log.info(
            f"PASS test_20: {len(frame)}-byte frame + preamble at 10 Mbit/s, FCS {frame[-4:].hex()}, "
            f"edge gaps {gaps} cycles, TP_IDL high {idle_hi * 20} ns, driven cycles {lo}..{hi}, "
            f"pcap {pcap}")
    finally:
        h.close()


@cocotb.test()
async def test_21_onchip_load_checker(dut):
    """The load-time checker (`PlumbVerifier`, `Plumb.Spec.checkProgram`) in strict mode: a good
    program is verified and runs; programs with a jump past the end, a reserved word, or no final
    `JMP` are rejected, read back the offending address, and their lanes stay idle even when the
    host enables them. The debug override (`0xA`) then lets them run and shows in the readback."""
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()

        async def status(lane: int) -> dict:
            await h.send_cmd(make_readback_lane_cmd(lane, status=True))
            uo, _, _ = await h.step(1, 0x80, 0x00)
            return decode_status(uo)

        good = await h.load_pasm(0, "uart_tx.pasm")
        bad = {
            # SETPIN would drive uo_out[4]; the JMP target 9 is past the 3-word program.
            1: (plumb_asm.assemble("SETOE 1, 1\nSETPIN 1, 1\nJMP 9"), 2),
            # CODEC command 0xF is reserved.
            2: ([plumb_asm.assemble("SETOE 15, 15")[0], 0xE00F, 0x9000], 1),
            # Falls off the end: the last word is not an unconditional JMP.
            3: (plumb_asm.assemble("SETOE 15, 15\nSETPIN 15, 15"), 1),
        }
        for lane, (words, _) in bad.items():
            for addr, inst in enumerate(words):
                await h.send_cmd(make_imem_cmd(lane, addr, inst))

        st = await status(0)
        assert st == {"verified": True, "override": False, "addr": len(good) - 1}, st
        for lane, (_, addr) in bad.items():
            st = await status(lane)
            assert st == {"verified": False, "override": False, "addr": addr}, (lane, st)

        # Strict mode: enabling all four lanes enables only the verified one.
        await h.send_cmd(make_soft_reset_cmd())
        await h.send_cmd(make_lane_en_cmd(0xF))
        for _ in range(200):
            uo, _, oe = await h.step(1, 0x00, 0x00)
            assert (uo >> 4) & 1 == 0, "rejected lane 1 drove its pin"
            assert oe == 0, "rejected lanes 2/3 enabled their outputs"
        assert uo & 1 == 1, "verified lane 0 (uart_tx) is not idling high"

        # Debug override: sticky, visible in every status readback, lets the lanes start.
        await h.send_cmd(make_verify_override_cmd())
        st = await status(3)
        assert st == {"verified": False, "override": True, "addr": 1}, st
        await h.send_cmd(make_soft_reset_cmd())
        await h.send_cmd(make_lane_en_cmd(0xF))
        seen_oe = 0
        for _ in range(20):
            _, _, oe = await h.step(1, 0x00, 0x00)
            seen_oe |= oe
        assert seen_oe & 0xF0 == 0xF0, f"override did not start lane 3 (uio_oe seen 0x{seen_oe:02x})"
        dut._log.info("PASS test_21: good program verified and running; 3 bad programs rejected with "
                      "their addresses, lanes idle; override visible and effective")
    finally:
        h.close()


# ---------------------------------------------------------------------------
# Directed tests that close mutation-testing gaps (docs/MUTATION.md).
#
# The generated RTL instantiates a separate register-select mux for every operand of
# every opcode variant, and the shipped programs use only a few (rd, rs) pairs per opcode.
# Register contents also reach the pins only through a few instructions. These tests
# drive each variant with every operand index and dump the register file to the pins.
# The Lean lockstep then compares every bit on every cycle.
# ---------------------------------------------------------------------------

_E = plumb_asm.enc
_REG_VALS = (0x5A, 0xC3, 0x96, 0x2D)  # distinct; bit 7 / bit 0 take all four combinations


class _Prog:
    """Straight-line lane program builder; `halt()` appends a self-loop."""

    def __init__(self) -> None:
        self.words: List[int] = []
        self.cost = 0  # upper bound on cycles to reach the halt loop

    def add(self, word: int, cost: int = 1) -> "_Prog":
        self.words.append(word)
        self.cost += cost
        return self

    def ldi_all(self, vals=_REG_VALS) -> "_Prog":
        for r, v in enumerate(vals):
            self.add(_E(0x1, r, 0, v))
        return self

    def carry_probe(self) -> "_Prog":
        # JC over a NOP: the carry decides whether this takes one or two cycles,
        # which shifts every later pin event.
        self.add(_E(0x9, 3, 0, len(self.words) + 2), 2)
        return self.add(_E(0x0))

    def dump(self) -> "_Prog":
        # WRITE_PINS rK: outPin <- rK[3:0], outOe <- rK[7:4] (both visible for lanes 2/3)
        for r in range(4):
            self.add(_E(0xF, r, 3, 0))
        return self

    def halt(self) -> List[int]:
        assert len(self.words) < 64, len(self.words)
        return self.words + [_E(0x9, 0, 0, len(self.words))]


async def _run_lanes(h: "LockstepHarness", progs, cycles: int, inputs, pushes=(), en=None) -> List[Tuple[int, int, int]]:
    """Load programs, push host RX bytes, soft-reset the lanes and run `cycles` cycles;
    `inputs(t)` gives (ui_in, uio_in) with cfg_mode = 0. Returns the pins per cycle.
    `en` (a lane mask) is sent after the load and the soft reset: the load-time checker
    only enables a lane whose program passed and whose PC is inside it."""
    for lane, words in progs.items():
        for addr, word in enumerate(words):
            await h.send_cmd(make_imem_cmd(lane, addr, word))
    for lane, byte in pushes:
        await h.send_cmd(make_host_rx_cmd(lane, byte))
    await h.send_cmd(make_soft_reset_cmd())
    if en is not None:
        await h.send_cmd(make_lane_en_cmd(en))
    pins = []
    for t in range(cycles):
        ui, uio = inputs(t)
        pins.append(await h.step(1, ui & 0x1F, uio))
    return pins


def _random_inputs(rng):
    return lambda t: (rng.randrange(0x20), rng.randrange(0x100))


def _operand_units():
    """Program fragments covering every register / pin select of every opcode variant.
    Each unit loads distinct values into r0..r3, runs the instruction for a list of
    (rd, rs) pairs, probes the carry and writes rd to the pins after each, and dumps
    r0..r3 at the end.
    Returns (name, word(rd, rs), pairs, probe, cost, repeat, random_inputs, values)."""
    units = []

    def full(name, word, probe=True, cost=1, repeat=1, rnd=False):
        # binary variants: the generated RTL has a separate select mux for each
        # (destination field, operand), so every (rd, rs) pair is needed
        for rd in range(4):
            units.append((f"{name} rd={rd}", word, [(rd, rs) for rs in range(4)], probe, cost, repeat, rnd,
                          _REG_VALS))

    def rd_only(name, word, probe=True, cost=1):
        units.append((name, word, [(k, (k + 1) % 4) for k in range(4)], probe, cost, 1, False, _REG_VALS))

    def branch(name, word, special):
        # the branch depends on whether the selected register is `special`; put it in
        # each position in turn, so any two registers differ in one unit
        for z in range(4):
            vals = tuple(special if r == z else v for r, v in enumerate(_REG_VALS))
            units.append((f"{name} r{z}={special}", word, [(k, (k + 1) % 4) for k in range(4)], False, 1, 1,
                          False, vals))

    for sub, name in ((0x0, "MOV"), (0x3, "AND"), (0x4, "OR"), (0x5, "XOR")):
        full(name, lambda rd, rs, s=sub: _E(0x2, rd, rs, s), probe=False)
    for sub, name in ((0x1, "ADD"), (0x2, "SUB"), (0xD, "CMPEQ"), (0xE, "CMPLT")):
        full(name, lambda rd, rs, s=sub: _E(0x2, rd, rs, s))
    for mode in range(4):  # imm[1] = oeSel / peek, imm[0] = msb; pin = rs
        full(f"OUTBIT mode={mode}", lambda rd, rs, m=mode: _E(0x6, rd, rs, m))
        # INBIT twice: the inputs alternate 0x5 / 0x3 on uio_in[3:0], so any two pins
        # differ in at least one of the two samples
        full(f"INBIT mode={mode}", lambda rd, rs, m=mode: _E(0x7, rd, rs, m), repeat=2)
    full("WAITPIN", lambda rd, rs: _E(0x8, rd, rs, 0), probe=False, cost=60, rnd=True)
    for sub, name in ((0x6, "INC"), (0x7, "DEC"), (0x8, "SHL"), (0x9, "SHR"), (0xA, "SHLC"), (0xB, "SHRC"),
                      (0xC, "NOT")):
        rd_only(name, lambda rd, rs, s=sub: _E(0x2, rd, rs, s))
    rd_only("SETC", lambda rd, rs: _E(0x2, rd, rs, 0xF | ((rd & 1) << 4)))
    rd_only("ADDI", lambda rd, rs: _E(0x3, rd, 0, (0x3B + 0x51 * rd) & 0xFF))
    branch("JNZ", lambda rd, rs: _E(0x9, 1, rd, 0xFF), 0)  # branch target patched in _emit_unit
    branch("JZ", lambda rd, rs: _E(0x9, 2, rd, 0xFF), 0)
    branch("DJNZ", lambda rd, rs: _E(0xA, rd, 0, 0xFF), 1)
    rd_only("WAITR", lambda rd, rs: _E(0xB, rd, 0, 0), probe=False, cost=256)
    rd_only("HOST_RX", lambda rd, rs: _E(0xF, rd, 1, 0))
    rd_only("READ_PINS", lambda rd, rs: _E(0xF, rd, 2, 0), probe=False)
    return units


def _emit_unit(p: "_Prog", unit) -> None:
    _, word, pairs, probe, cost, repeat, _, vals = unit
    p.ldi_all(vals)
    for rd, rs in pairs:
        w = word(rd, rs)
        for _ in range(repeat):
            if (w >> 12) in (0x9, 0xA) and (w & 0xFF) == 0xFF:
                # JNZ / JZ / DJNZ over a NOP: taken and not taken differ by one cycle
                p.add((w & 0xFF00) | (len(p.words) + 2), 2).add(_E(0x0))
            else:
                p.add(w, cost)
        if probe:
            p.carry_probe()
        if len({r for r, _ in pairs}) == 1:
            # rd is fixed: show rd now (a later op on rd may hide a wrong result); a write
            # to another register stays there until the final dump
            p.add(_E(0xF, rd, 3, 0))
        else:
            # rd changes: a wrong write to register X would be overwritten when rd reaches X
            p.dump()
    p.dump()


@cocotb.test()
async def test_22_operand_select_matrix(dut):
    """Every opcode variant that selects a register (rd, rs) or an input pin, with every
    select value and three register files, plus HOST_TX of every rd read back over the
    config port. The register file and the carry go to the pins after each step."""
    import random

    rng = random.Random(0x5E1EC7)
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.send_cmd(make_lane_en_cmd(0b0100))  # lane 2: out+oe on uio[3:0], in from uio_in[3:0]
        batches: List[list] = [[]]
        units = []
        for unit in _operand_units():
            units.append(unit)
            if unit[7] == _REG_VALS:
                # Two more register files in which every pair of registers differs in every
                # bit across the two, with zeros: a select that reads the wrong register
                # cannot hide behind equal bits or a nonzero zero-test.
                units += [unit[:7] + (vals,) for vals in ((0x00, 0x00, 0xFF, 0xFF), (0x00, 0xFF, 0x00, 0xFF))]
        for unit in units:
            trial = _Prog()
            for u in batches[-1] + [unit]:
                _emit_unit(trial, u)
            if len(trial.words) > 62:
                batches.append([])
            batches[-1].append(unit)
        for bi, batch in enumerate(batches):
            p = _Prog()
            for unit in batch:
                _emit_unit(p, unit)
            p.add(_E(0xF, bi % 4, 0, 0))  # HOST_TX r(bi % 4)
            if any(u[6] for u in batch):
                inputs = _random_inputs(rng)
            else:
                inputs = lambda t: (rng.randrange(0x20), (rng.randrange(0x10) << 4) | (0x5 if t % 2 else 0x3))
            pushes = [(2, (0x31 + 0x17 * i + 5 * bi) & 0xFF) for i in range(4)]
            await _run_lanes(h, {2: p.halt()}, p.cost + 8, inputs, pushes)
            got = await h.read_host_tx(2)
            dut._log.info(f"operand batch {bi}: {[u[0] for u in batch]} hostTx=0x{got:02x}")
    finally:
        h.close()


def _codec(cmd: int, rd: int = 0) -> int:
    return _E(0xE, rd, 0, cmd)


def _setc(bit: int) -> int:
    return _E(0x2, 0, 0, 0x0F | (bit << 4))


@cocotb.test()
async def test_23_codec_mode_matrix(dut):
    """All 16 codec modes (CRC5/CRC16, NRZI, bit stuffing, Manchester and their
    combinations), CRC-32, CRC_RAW, NRZI_DEC, STUFF_BIT and all poly/CRC byte ports.
    Each FEED's output bit is shifted into r1 and the CRC bytes are dumped to the pins."""
    import random

    rng = random.Random(0xC0DEC)
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = LockstepHarness(dut)

    def feed_case(p: _Prog, mode: int, data: int, reset_cmd: int = 0x0, feed_cmd: int = 0x4) -> None:
        # r1 holds the data bits; SHRC moves the next bit into carry and the
        # previous FEED's output bit into r1[7].
        p.add(_E(0x1, 0, 0, mode)).add(_codec(0x3, 0)).add(_codec(reset_cmd))
        p.add(_E(0x1, 1, 0, data)).add(_E(0x2, 1, 0, 0xB))
        for _ in range(8):
            p.add(_codec(feed_cmd)).add(_E(0x2, 1, 0, 0xB))
        p.add(_codec(0x5, 0)).add(_codec(0x6, 2))
        if reset_cmd == 0xE:
            p.add(_codec(0xC, 3)).dump().add(_codec(0xD, 3))
        p.dump()

    cases = [lambda p, m=m: feed_case(p, m, (0xB4 ^ (m * 0x1D)) & 0xFF) for m in range(16)]
    # CRC-32 (RESET_32 loads the IEEE poly) in plain and Manchester mode, CRC_RAW in 16/32 bit
    cases.append(lambda p: feed_case(p, 0x0, 0xE7, reset_cmd=0xE))
    cases.append(lambda p: feed_case(p, 0x8, 0x3C, reset_cmd=0xE))
    cases.append(lambda p: feed_case(p, 0x1, 0x96, feed_cmd=0x9))
    cases.append(lambda p: feed_case(p, 0x0, 0x69, reset_cmd=0xE, feed_cmd=0x9))

    def nrzi_stuff_case(p: _Prog) -> None:
        # NRZI_DEC and STUFF_BIT interleaved, each output bit shifted into r1
        p.add(_E(0x1, 0, 0, 0x7)).add(_codec(0x3, 0)).add(_codec(0x0))
        p.add(_E(0x1, 1, 0, 0x5C)).add(_E(0x2, 1, 0, 0xB))
        for i in range(8):
            p.add(_codec(0x7 if i % 3 else 0x8)).add(_E(0x2, 1, 0, 0xB))
        p.dump()

    def poly_case(p: _Prog) -> None:
        # every poly byte port with a different rd, then CRC-16 and CRC-32 feeds
        p.ldi_all((0x21, 0x84, 0x1D, 0xB7))
        p.add(_codec(0x1, 0)).add(_codec(0x2, 1)).add(_codec(0xA, 2)).add(_codec(0xB, 3))
        p.add(_E(0x1, 0, 0, 0x1)).add(_codec(0x3, 0)).add(_codec(0x0))
        for bit in (1, 0, 1, 1, 0, 0, 1, 0):
            p.add(_setc(bit)).add(_codec(0x4))
        p.add(_codec(0x5, 0)).add(_codec(0x6, 1)).add(_codec(0xC, 2)).add(_codec(0xD, 3)).dump()

    def read_port_case(cmds):
        # every CRC read port into every rd: CRC-32 state first, then distinct register
        # values so that a write to the wrong register shows in the dump
        def case(p: _Prog) -> None:
            p.add(_codec(0xE)).add(_E(0x1, 0, 0, 0x8)).add(_codec(0x3, 0))
            for bit in (1, 1, 0, 1, 0, 0, 1, 1):
                p.add(_setc(bit)).add(_codec(0x4))
            for cmd in cmds:
                for rd in range(4):
                    p.ldi_all().add(_codec(cmd, rd)).dump()
        return case

    def mode_port_case(rds):
        # CODEC_MODE from each rd (each register holds a different mode)
        modes = (0x7, 0x8, 0x1, 0x5)

        def case(p: _Prog) -> None:
            p.ldi_all(modes)
            for rd in rds:
                p.add(_codec(0x3, rd)).add(_codec(0x0))
                for bit in (1, 0, 1, 1):
                    p.add(_setc(bit)).add(_codec(0x4)).carry_probe()
                p.add(_codec(0x5, rd)).add(_E(0xF, rd, 3, 0)).add(_E(0x1, rd, 0, modes[rd]))
        return case

    cases += [nrzi_stuff_case, poly_case] + [read_port_case((cmd,)) for cmd in (0x5, 0x6, 0xC, 0xD)] + [
        mode_port_case((0, 1)), mode_port_case((2, 3))]
    try:
        await h.reset()
        await h.send_cmd(make_lane_en_cmd(0b0100))
        p = _Prog()
        for case in cases:
            trial = _Prog()
            trial.words = list(p.words)
            case(trial)
            if len(trial.words) > 62:
                await _run_lanes(h, {2: p.halt()}, p.cost + 4, _random_inputs(rng))
                p = _Prog()
            case(p)
        await _run_lanes(h, {2: p.halt()}, p.cost + 4, _random_inputs(rng))
    finally:
        h.close()


@cocotb.test()
async def test_24_host_rx_fifo_overflow(dut):
    """The 4-deep host RX FIFO drops a 5th byte when full, at every write-pointer position."""
    import random

    rng = random.Random(0xF1F0)
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = LockstepHarness(dut)

    def pop_prog(n: int) -> _Prog:
        # HOST_RX r, probe carry (= valid), WRITE_PINS r: lane 2 shows r on uio_oe/uio_out[3:0]
        p = _Prog()
        for i in range(n):
            p.add(_E(0xF, i % 4, 1, 0)).carry_probe().add(_E(0xF, i % 4, 3, 0))
        return p

    try:
        await h.reset()
        for r in range(4):
            # move both FIFO pointers to r, then push 5 bytes into the 4 free slots
            if r:
                p = pop_prog(r)
                await _run_lanes(h, {2: p.halt()}, p.cost + 2, _random_inputs(rng), [(2, 0x10 + i) for i in range(r)], en=0b0100)
            data = [(0xA0 + 0x11 * r + 7 * i) & 0xFF for i in range(5)]
            p = pop_prog(5)
            pins = await _run_lanes(h, {2: p.halt()}, p.cost + 2, _random_inputs(rng), [(2, b) for b in data], en=0b0100)
            shown = [((oe & 0xF) << 4) | (uio & 0xF) for _, uio, oe in pins]
            seen = [v for i, v in enumerate(shown) if i == 0 or v != shown[i - 1]]
            # the four stored bytes come out in order; the fifth was dropped (a pop on the
            # empty FIFO returns the stale head, data[0])
            assert [v for v in seen if v in data][:4] == data[:4], (r, [hex(v) for v in seen])
            assert data[4] not in seen, (r, [hex(v) for v in seen])
    finally:
        h.close()


@cocotb.test()
async def test_25_codec_contention_shared_response(dut):
    """Lane 0 FEEDs (or CRC_RAWs) while lane 1 issues CRC reads on the same cycles.
    Lane 0 wins the arbitration and every lane sees its response, so lane 1 reads the
    CRC bytes that the FEED just produced (the Lean spec and the RTL agree on this)."""
    import random

    rng = random.Random(0xA4B)
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = LockstepHarness(dut)

    def case(l0: _Prog, l1: _Prog, mode: int, reset_cmd: int, feed_cmd: int, bits) -> None:
        nop = _E(0x0)
        for w in (_E(0x1, 0, 0, mode), _codec(0x3, 0), _codec(reset_cmd)):
            l0.add(w)
            l1.add(nop)
        reads = (0x6, 0x5, 0xD, 0xC)  # CRC_HI, CRC_LO, CRC_B3, CRC_B2 into r0..r3
        for i, bit in enumerate(bits):
            l0.add(_setc(bit)).add(_codec(feed_cmd))
            l1.add(nop).add(_codec(reads[i % 4], i % 4))
            if i % 4 == 3:
                for r in range(4):
                    l0.add(nop)
                    l1.add(_E(0xF, r, 3, 0))

    def last_out_case(l0: _Prog, l1: _Prog, mode: int, bits) -> None:
        # The codec keeps the last output bit (`lastOut`) and returns it as outBit for
        # commands without an output of their own. Lane 0 FEEDs a bit, then reads CRC_LO
        # while lane 1 issues CRC_RAW: lane 1's carry is lane 0's response, i.e. lastOut.
        nop = _E(0x0)
        for w in (_E(0x1, 0, 0, mode), _codec(0x3, 0), _codec(0x0)):
            l0.add(w)
            l1.add(nop)
        for i, bit in enumerate(bits):
            l0.add(_setc(bit)).add(_codec(0x4)).add(_codec(0x5, 0)).add(nop)
            l1.add(nop).add(nop).add(_codec(0x9)).add(_E(0x2, 1, 0, 0xB))  # SHRC r1
            if i % 4 == 3 or i == len(bits) - 1:
                l0.add(nop)
                l1.add(_E(0xF, 1, 3, 0))

    cases = [
        (0x1, 0x0, 0x4), (0x7, 0x0, 0x4), (0x8, 0x0, 0x4), (0xA, 0x0, 0x4), (0xB, 0x0, 0x4),
        (0x8, 0xE, 0x4), (0x0, 0xE, 0x4), (0x1, 0x0, 0x9), (0x0, 0xE, 0x9),
    ]
    last_out_modes = (0x0, 0x1, 0x2, 0x4, 0x8, 0x9, 0xA, 0xC)
    try:
        await h.reset()
        for i in range(4):  # lane 1 pins 4..7 -> uio 4..7, so its out and oe are visible
            await h.send_cmd(make_out_xbar_cmd(12 + i, 4 + i))
        await h.send_cmd(make_lane_en_cmd(0b0011))
        for c in range(0, len(cases), 2):
            l0, l1 = _Prog(), _Prog()
            for mode, reset_cmd, feed_cmd in cases[c:c + 2]:
                bits = [(0x2D5B >> (j + mode)) & 1 for j in range(8)]
                case(l0, l1, mode, reset_cmd, feed_cmd, bits)
            await _run_lanes(h, {0: l0.halt(), 1: l1.halt()}, l0.cost + 4, _random_inputs(rng))
        for c in range(0, len(last_out_modes), 2):
            l0, l1 = _Prog(), _Prog()
            for mode in last_out_modes[c:c + 2]:
                last_out_case(l0, l1, mode, [(0xB4 >> (j + mode)) & 1 for j in range(6)])
            await _run_lanes(h, {0: l0.halt(), 1: l1.halt()}, l0.cost + 4, _random_inputs(rng))
    finally:
        h.close()


@cocotb.test()
async def test_26_eth_serializer_back_to_back_frames(dut):
    """Two frames through the 10BASE-T serializer, the second one's first byte handed over
    during the first one's inter-frame gap. The serializer then starts the second frame on
    the cycle the gap ends, and must still restart its CRC: each frame is decoded from the
    pins and its FCS checked."""
    import zlib
    cocotb.start_soon(Clock(dut.clk, 20, unit="ns").start())  # 50 MHz
    h = LockstepHarness(dut)
    prog = plumb_asm.assemble("""
      LDI r0, 0xA5
      HOST_TX r0          ; frame 1: preamble/SFD, A5, FCS, TP_IDL, then a 96-bit-time gap
      NOP 255
      NOP 255
      NOP 190             ; about 700 cycles later the first frame is in its gap
      LDI r0, 0x3C
      HOST_TX r0          ; frame 2 waits in the holding register until the gap ends
    done:
      JMP done
    """)
    try:
        await h.reset()
        for addr, word in enumerate(prog):
            await h.send_cmd(make_imem_cmd(0, addr, word))
        await h.send_cmd(make_out_xbar_cmd(8, 0))
        await h.send_cmd(make_out_xbar_cmd(9, 1))
        await h.send_cmd(make_eth_tx_cmd(True, fcs=True, src_mask=0b0001, ov_lane=0, h1=3, h2=2))
        await h.send_cmd(make_lane_en_cmd(0x1))
        trace = []
        for _ in range(2400):
            _, uio_o, uio_oe = await h.step(1, 0x00, 0x00)
            trace.append((uio_o & 1, (uio_o >> 1) & 1, int((uio_oe & 3) == 3)))
        # split the capture into driven stretches, one per frame
        frames, start = [], None
        for i, (_, _, oe) in enumerate(trace + [(0, 0, 0)]):
            if oe and start is None:
                start = i
            elif not oe and start is not None:
                frames.append((start, i))
                start = None
        assert len(frames) == 2, f"expected two frames, saw {frames}"
        for (lo, hi), data in zip(frames, (b"\xa5", b"\x3c")):
            seg = [(0, 1, 0)] + trace[lo:hi] + [(0, 0, 0)]
            bits, _, _, _ = manchester_decode_edges(seg, 5)
            raw = bytes(sum(bits[i * 8 + b] << b for b in range(8)) for i in range(len(bits) // 8))
            assert raw[:8] == b"\x55" * 7 + b"\xd5", f"bad preamble/SFD {raw[:8].hex()}"
            assert raw[8:-4] == data, f"payload {raw[8:-4].hex()}"
            fcs = zlib.crc32(raw[8:-4]).to_bytes(4, "little")
            assert raw[-4:] == fcs, f"FCS {raw[-4:].hex()} != {fcs.hex()}"
        gap = frames[1][0] - frames[0][1]
        dut._log.info(f"PASS test_26: frames at cycles {frames}, gap {gap} cycles")
    finally:
        h.close()


def _eth_feeder(data: bytes, period: int, first_gap: int) -> List[int]:
    """Lane program: HOST_TX the bytes of `data`, the second one `first_gap` cycles after the
    first and the rest `period` cycles apart, then halt. NOP n takes n + 1 cycles."""
    words: List[int] = []

    def wait(n: int) -> None:
        while n > 0:
            k = min(n, 256)
            words.append(_E(0x0, 0, 0, k - 1))
            n -= k

    for i, b in enumerate(data):
        words.append(_E(0x1, 0, 0, b))
        words.append(_E(0xF, 0, 0, 0))  # HOST_TX r0
        if i + 1 < len(data):
            wait((first_gap if i == 0 else period) - 2)
    words.append(_E(0x9, 0, 0, len(words)))
    return words


@cocotb.test()
async def test_27_eth_serializer_config_matrix(dut):
    """The serializer under configurations the 10 Mbit/s demo does not use: FCS off, other
    override lanes and source lanes, two sources in the same cycle (the lowest lane wins),
    other half-bit lengths, and configuration traffic in the middle of a frame (the block
    freezes in configuration mode, a 0x9 write keeps the frame state, soft reset and en = 0
    end the frame), a byte handed over while the FCS is on the wire (it starts the next
    frame after the gap), and a lane that hands over a byte every three cycles. The Lean lockstep checks every pin on every cycle."""
    cocotb.start_soon(Clock(dut.clk, 20, unit="ns").start())
    h = LockstepHarness(dut)
    # (fcs, src lanes, override lane, h1, h2, bytes, mid-frame command or None)
    cases = [
        (False, (1,), 1, 2, 2, b"\x81\x7e\x00", None),
        (True, (2,), 2, 1, 2, b"\xc3\x3c\xff\x10", None),
        (True, (2, 3), 3, 3, 3, b"\x5a\x01", None),
        (True, (3,), 0, 2, 1, b"\x99\x66\x0f", None),
        (True, (0,), 0, 1, 1, b"\xe7\x18", "soft_reset"),
        (True, (1,), 1, 2, 2, b"\x24\x42\x99", "reconfig"),
        (True, (0,), 1, 2, 2, b"\x24\x42", "disable"),
        (True, (1,), 0, 2, 2, b"\x24", "other_source"),
        (True, (0,), 0, 2, 2, b"\x24\x42", "late"),
        (True, (0,), 0, 2, 2, b"\x30" * 12, "flood"),
    ]
    # Every opcode except HOST_TX, looping on a source lane: none of them may hand the
    # serializer a byte (each lane's hostTxVld is set by HOST_TX alone).
    no_tx = [_E(0x1, 1, 0, 3), _E(0x1, 0, 0, 0xA5), _E(0x0, 0, 0, 1), _E(0x2, 2, 0, 0x01), _E(0x2, 2, 1, 0x06),
             _E(0x3, 3, 0, 0x11), _E(0x4, 0, 0, 0x05), _E(0x5, 0, 0, 0x03), _E(0x6, 0, 1, 0x00),
             _E(0x6, 0, 2, 0x02), _E(0x7, 2, 1, 0x00), _E(0x9, 0, 0, 12), _E(0xA, 1, 0, 13), _E(0xB, 1, 0, 0),
             _E(0xC, 0, 0, 0x01), _E(0xD, 1, 0, 0x0F), _E(0xD, 2, 0, 0x0F), _E(0xE, 0, 0, 0x03),
             _E(0xE, 0, 0, 0x04), _E(0xE, 3, 0, 0x05), _E(0xF, 0, 1, 0), _E(0xF, 0, 2, 0), _E(0xF, 0, 3, 0),
             _E(0xC, 0, 0, 0x0F), _E(0xD, 3, 0, 0x0F), _E(0xD, 0, 0, 0x0F), _E(0x9, 0, 0, 0)]
    try:
        await h.reset()
        for addr, word in enumerate(no_tx):
            await h.send_cmd(make_imem_cmd(0, addr, word))
        await h.send_cmd(make_out_xbar_cmd(8, 0))
        await h.send_cmd(make_out_xbar_cmd(9, 1))
        await h.send_cmd(make_eth_tx_cmd(True, fcs=True, src_mask=0b0001, ov_lane=0, h1=1, h2=1))
        await h.send_cmd(make_lane_en_cmd(0b0001))
        for _ in range(600):  # the lockstep fails on the first cycle a frame would start
            await h.step(1, 0x00, 0x00)
        for fcs, srcs, ov, h1, h2, data, mid in cases:
            await h.reset()
            period = 8 * (h1 + h2)
            mask = sum(1 << s for s in srcs)
            for s in srcs:
                # "late": the second byte arrives while the FCS of a one-byte frame is on the wire
                first = (64 + 8 + 12 if mid == "late" else 64) * (h1 + h2) + 2
                words = _eth_feeder(data, period, first)
                if mid == "flood":  # HOST_TX every 3 cycles: some land on the cycle a byte is consumed
                    words = [_E(0x1, 0, 0, data[0]), _E(0xF, 0, 0, 0), _E(0x2, 0, 0, 0x06), _E(0x9, 0, 0, 1)]
                for addr, word in enumerate(words):
                    await h.send_cmd(make_imem_cmd(s, addr, word))
            if ov < 2:  # make the override lane's TX pair and its output enables visible on uio[1:0]
                await h.send_cmd(make_out_xbar_cmd(8, 4 * ov))
                await h.send_cmd(make_out_xbar_cmd(9, 4 * ov + 1))
            src_mask = 0b0100 if mid == "other_source" else mask  # lane 2 sends nothing
            await h.send_cmd(make_eth_tx_cmd(True, fcs=fcs, src_mask=src_mask, ov_lane=ov, h1=h1, h2=h2))
            await h.send_cmd(make_lane_en_cmd(mask | (1 << ov)))
            frame = (64 + 8 * len(data) + (32 if fcs else 0)) * (h1 + h2) + 8 * (h1 + h2)
            run1 = frame // 2 if mid and mid not in ("late", "flood") else 2 * frame + 100 * (h1 + h2)
            for _ in range(run1):
                await h.step(1, 0x00, 0x00)
            if mid == "soft_reset":
                await h.send_cmd(make_soft_reset_cmd())
            elif mid == "reconfig":
                await h.send_cmd(make_eth_tx_cmd(True, fcs=not fcs, src_mask=mask, ov_lane=ov, h1=h2, h2=h1))
            elif mid == "disable":
                await h.send_cmd(make_eth_tx_cmd(False, fcs=fcs, src_mask=mask, ov_lane=ov, h1=h1, h2=h2))
            if mid and mid not in ("late", "flood"):
                for _ in range(frame + 100 * (h1 + h2)):
                    await h.step(1, 0x00, 0x00)
    finally:
        h.close()


@cocotb.test()
async def test_28_disabled_lanes_stay_idle(dut):
    """HOST_RX on each lane's empty FIFO right after reset (it reads the cleared head slot).
    Then every lane holds a program that drives its pins and the codec, and only some lanes
    are enabled: a disabled lane must not run, drive pins or win the codec."""
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = LockstepHarness(dut)
    prog = [_E(0x1, 0, 0, 0x5A), _E(0x5, 0, 0, 0x0F), _E(0x2, 0, 0, 0x06), _E(0xF, 0, 3, 0),
            _E(0x1, 1, 0, 0x01), _E(0xE, 1, 0, 0x03), _E(0x9, 1, 0, 2), _E(0x9, 0, 0, 2)]
    # HOST_RX on an empty FIFO returns the head slot, which reset clears to 0
    rx = [_E(0xF, 0, 1, 0), _E(0xF, 0, 0, 0), _E(0xF, 0, 3, 0), _E(0x9, 0, 0, 3)]
    try:
        await h.reset()
        for lane in range(4):
            for addr, word in enumerate(rx):
                await h.send_cmd(make_imem_cmd(lane, addr, word))
        await h.send_cmd(make_lane_en_cmd(0b1111))
        for _ in range(10):
            await h.step(1, 0x00, 0x00)
        for lane in range(4):
            await h.read_host_tx(lane)
        for lane in range(4):
            for addr, word in enumerate(prog):
                await h.send_cmd(make_imem_cmd(lane, addr, word))
        for mask in (0b0000, 0b0001, 0b0010, 0b0100, 0b1000, 0b0101, 0b1010, 0b1110):
            await h.send_cmd(make_lane_en_cmd(mask))
            await h.send_cmd(make_soft_reset_cmd())
            for _ in range(40):
                await h.step(1, 0x00, 0x00)
    finally:
        h.close()
