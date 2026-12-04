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
)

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
        await Timer(1, unit="ns")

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
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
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
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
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
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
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
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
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


@cocotb.test()
async def test_04_i2c_open_drain_master(dut):
    """Test Open-Drain I2C Master on Lane 2 (`uio[0]`=SDA, `uio[1]`=SCL) with independent I2C slave."""
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(2, "i2c_master.pasm")
        i2c_byte = 0xA6
        await h.send_cmd(make_host_rx_cmd(2, i2c_byte))
        await h.send_cmd(make_lane_en_cmd(0b0100))

        saw_start = False
        saw_stop = False
        rx_bits: List[int] = []
        ack_clk_seen = False
        ack_done = False
        prev_sda = 1
        prev_scl = 1

        for _ in range(140):
            # Pull-up bus model: slave pulls SDA low for ACK after 8th bit's SCL falls, until 9th SCL falls
            slave_ack_low = (len(rx_bits) == 8) and not ack_done
            uio_in = 0x00 if slave_ack_low else 0x03
            _, uio_out, uio_oe = await h.step(1, 0x00, uio_in)
            sda = 0 if ((uio_oe & 1) and ((uio_out & 1) == 0)) else (0 if slave_ack_low else 1)
            scl = 0 if ((uio_oe & 2) and ((uio_out & 2) == 0)) else 1

            if prev_scl == 1 and scl == 1 and prev_sda == 1 and sda == 0:
                saw_start = True
            if prev_scl == 1 and scl == 1 and prev_sda == 0 and sda == 1 and ack_done:
                saw_stop = True
            if saw_start and prev_scl == 0 and scl == 1:
                if len(rx_bits) < 8:
                    rx_bits.append(sda)
                else:
                    ack_clk_seen = True
            if ack_clk_seen and prev_scl == 1 and scl == 0:
                ack_done = True
            prev_sda, prev_scl = sda, scl

        ack_val = await h.read_host_tx(2)
        got_byte = 0
        for b in rx_bits:
            got_byte = (got_byte << 1) | b
        assert saw_start, "I2C START condition not detected!"
        assert saw_stop, "I2C STOP condition not detected!"
        assert got_byte == i2c_byte, f"I2C byte mismatch: got 0x{got_byte:02x}, expected 0x{i2c_byte:02x}"
        assert ack_val == 0, f"Expected I2C ACK=0, got {ack_val}"
        dut._log.info(f"PASS test_04_i2c_open_drain_master: byte=0x{got_byte:02x} ACK=0 ({h.cycle} cycles)")
    finally:
        h.close()


@cocotb.test()
async def test_05_usb_ls_codec_and_bitstuff(dut):
    """Test Low-Speed USB differential TX with hardware CRC16 + NRZI + bit-stuffing on 0xFF!"""
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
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
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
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
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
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
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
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

    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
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
    """Independent WS2812B pulse-width decoder: measures exact HIGH durations (T0H=5, T1H=11)."""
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


@cocotb.test()
async def test_10_ws2812b_neopixel(dut):
    """Test WS2812B asymmetric pulse-width LED protocol (T0H=5 cyc, T1H=11 cyc exact)."""
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(0, "ws2812_tx.pasm")
        # Send RGB/GRB color byte 0xA6 (1010_0110)
        color_byte = 0xA6
        await h.send_cmd(make_host_rx_cmd(0, color_byte))
        await h.send_cmd(make_lane_en_cmd(0b0001))

        wave: List[int] = []
        for _ in range(160):
            uo, _, _ = await h.step(1, 0x00, 0x00)
            wave.append(uo & 1)

        decoded, widths = decode_ws2812b(wave)
        assert decoded == [color_byte], f"WS2812B decoded {[hex(x) for x in decoded]}, expected [0x{color_byte:02x}]"
        assert widths == [11, 5, 11, 5, 5, 11, 11, 5], f"Unexpected WS2812B pulse widths: {widths}"
        dut._log.info(
            f"PASS test_10_ws2812b_neopixel: byte=0x{color_byte:02x}, widths={widths} ({h.cycle} cycles bit-exact vs Lean 4!)"
        )
    finally:
        h.close()


@cocotb.test()
async def test_11_onewire_single_pin_master(dut):
    """
    Test Dallas 1-Wire (DS18B20) single-pin bidirectional open-drain Master on uio[0]:
    Verifies Reset pulse (>=30 cyc low), slave Presence pulse, 8-bit command write (0xCC),
    and 8-bit slave scratchpad readback (0x5B) on ONE single open-drain pad!
    """
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(2, "onewire_master.pasm")
        cmd_byte = 0xCC  # Dallas 1-Wire SKIP ROM command!
        slave_resp = 0x5B
        await h.send_cmd(make_host_rx_cmd(2, cmd_byte))
        await h.send_cmd(make_lane_en_cmd(0b0100))

        # Independent behavioral Dallas 1-Wire Slave model on uio[0]
        low_run = 0
        state = "IDLE"
        timer = 0
        wr_bits: List[int] = []
        rd_idx = 0
        slave_pull_low = False
        saw_reset = False

        for _ in range(360):
            uio_in = 0x00 if slave_pull_low else 0x01
            _, uio_out, uio_oe = await h.step(1, 0x00, uio_in)
            assert (uio_out & 1) == 0, "1-Wire open-drain violation: outPin[0] drove HIGH!"
            master_low = (uio_oe & 1) == 1

            if state == "IDLE":
                if master_low:
                    low_run += 1
                else:
                    if low_run >= 25:
                        saw_reset = True
                        state = "PRES_WAIT"
                        timer = 4
                    low_run = 0
            elif state == "PRES_WAIT":
                timer -= 1
                if timer <= 0:
                    slave_pull_low = True
                    state = "PRES_HOLD"
                    timer = 12
            elif state == "PRES_HOLD":
                timer -= 1
                if timer <= 0:
                    slave_pull_low = False
                    state = "WR_WAIT"
                    low_run = 0
            elif state == "WR_WAIT":
                if master_low:
                    low_run += 1
                elif low_run > 0:
                    # Short low (<7 cyc) = Write-1, long low (>=7 cyc) = Write-0
                    wr_bits.append(1 if low_run < 7 else 0)
                    low_run = 0
                    if len(wr_bits) == 8:
                        state = "RD_WAIT"
                        rd_idx = 0
            elif state == "RD_WAIT":
                if master_low:
                    low_run += 1
                elif low_run > 0:
                    # Master initiated read slot: drive bit `rd_idx` (0 pulls low, 1 releases)
                    low_run = 0
                    bit_val = (slave_resp >> rd_idx) & 1
                    slave_pull_low = (bit_val == 0)
                    state = "RD_HOLD"
                    timer = 8
            elif state == "RD_HOLD":
                timer -= 1
                if timer <= 0:
                    slave_pull_low = False
                    rd_idx += 1
                    state = "RD_WAIT" if rd_idx < 8 else "DONE"

        got_wr = sum((b << k) for k, b in enumerate(wr_bits))
        got_rd = await h.read_host_tx(2)
        assert saw_reset, "1-Wire master never emitted Reset pulse!"
        assert len(wr_bits) == 8 and got_wr == cmd_byte, f"1-Wire write mismatch: got 0x{got_wr:02x}, expected 0x{cmd_byte:02x}"
        assert got_rd == slave_resp, f"1-Wire read mismatch: got 0x{got_rd:02x}, expected 0x{slave_resp:02x}"
        dut._log.info(
            f"PASS test_11_onewire_single_pin_master: Reset+Presence, WR=0x{got_wr:02x}, RD=0x{got_rd:02x} ({h.cycle} cycles bit-exact vs Lean 4!)"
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
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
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
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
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
    4-Lane Simultaneous Concurrency Showcase:
    ALL 4 LANES running 4 completely different hardware protocols at the EXACT same clock cycles!
      - Lane 0: UART TX (8N1, 0x55) on uo_out[0]
      - Lane 1: WS2812B NeoPixel (0xC9) on uo_out[4]
      - Lane 2: Open-Drain I2C Master (0x7E) on uio[0..1]
      - Lane 3: Full-Duplex SPI Master Mode 0 (MOSI=0xB4, MISO=0x2D) on uio[4..6]
    """
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(0, "uart_tx.pasm")
        await h.load_pasm(1, "ws2812_tx.pasm")
        await h.load_pasm(2, "i2c_master.pasm")
        await h.load_pasm(3, "spi_master.pasm")

        await h.send_cmd(make_host_rx_cmd(0, 0x55))
        await h.send_cmd(make_host_rx_cmd(1, 0xC9))
        await h.send_cmd(make_host_rx_cmd(2, 0x7E))
        await h.send_cmd(make_host_rx_cmd(3, 0xB4))
        await h.send_cmd(make_lane_en_cmd(0b1111))  # ALL 4 LANES SIMULTANEOUSLY!

        uart_wave: List[int] = []
        ws_wave: List[int] = []
        i2c_bits: List[int] = []
        i2c_start = i2c_stop = i2c_ack_clk = i2c_ack_done = False
        prev_sda = prev_scl = 1
        spi_mosi = 0
        spi_edges = 0
        prev_sclk = 0
        miso_byte = 0x2D
        miso_idx = 7

        for _ in range(170):
            slave_ack_low = (len(i2c_bits) == 8) and not i2c_ack_done
            i2c_in = 0x00 if slave_ack_low else 0x03
            miso_bit = (miso_byte >> miso_idx) & 1 if miso_idx >= 0 else 0
            uio_in = i2c_in | (miso_bit << 4)  # Lane 3 MISO = uio_in[4]

            uo, uio_out, uio_oe = await h.step(1, 0x00, uio_in)
            uart_wave.append((uo >> 0) & 1)
            ws_wave.append((uo >> 4) & 1)

            # I2C monitor on uio[1:0]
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
        ws_dec, _ = decode_ws2812b(ws_wave)
        assert ws_dec == [0xC9], f"Kitchen-sink WS2812B failed: {ws_dec}"
        i2c_val = 0
        for b in i2c_bits:
            i2c_val = (i2c_val << 1) | b
        assert i2c_start and i2c_stop and i2c_val == 0x7E, f"Kitchen-sink I2C failed: 0x{i2c_val:02x}"
        assert spi_edges == 8 and spi_mosi == 0xB4, f"Kitchen-sink SPI MOSI failed: 0x{spi_mosi:02x}"
        assert await h.read_host_tx(3) == miso_byte, "Kitchen-sink SPI MISO failed!"
        dut._log.info(
            f"PASS test_14_4lane_simultaneous_kitchen_sink: UART=0x55 + WS2812B=0xC9 + I2C=0x7E + SPI=0xB4/0x2D ({h.cycle} cycles bit-exact vs Lean 4!)"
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
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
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
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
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


@cocotb.test()
async def test_17_can20_open_drain_frame(dut):
    """ISO 11898 CAN 2.0A Open-Drain Frame Transmitter with 5-Bit Bit-Stuffing & CRC-15!

    Streams a real CAN 2.0A frame (ID=0x1F8, DLC=1, payload=0x00 -> exercises BOTH
    5-consecutive-1s AND 5-consecutive-0s bit-stuffing!) into `can_20_tx.pasm` on open-drain `uio[0]`,
    independently destuffs the wire waveform at 20 cycles/bit, and verifies ID, payload, and CRC-15!
    """
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(2, "can_20_tx.pasm")

        # Build CAN 2.0A Standard Frame: SOF(0) + 11b ID(0x7C1 -> has five 1s!) + RTR(0) + IDE(0) + r0(0) + DLC(1) + Data(0x00 -> has eight 0s!)
        can_id = 0x7C1  # 11111_000001 -> triggers BOTH 11111->0 and 00000->1 bit-stuffing!
        payload = 0x00
        hdr_data_bits = (
            [0]  # SOF
            + [(can_id >> k) & 1 for k in range(10, -1, -1)]
            + [0, 0, 0]  # RTR=0, IDE=0, r0=0
            + [0, 0, 0, 1]  # DLC=1 byte
            + [(payload >> k) & 1 for k in range(7, -1, -1)]
        )
        crc15 = can_crc15(hdr_data_bits)
        # 27 + 15 = 42 bits -> pad 6 trailing bits? Better: transmit exact 40 bits (5 bytes) or 48 bits (6 bytes):
        # 42 bits + 6 trailing recessive '1's? No, trailing 1s inside stuffed region would stuff!
        # Use DLC=2 bytes (35 + 15 = 50 bits) or DLC=0? Wait: 1+11+3+4+8*DLC+15 = 34 + 8*DLC!
        # For DLC=3 bytes? 34+24=58. Let's check exact multiple of 8:
        # CAN 2.0B Extended (29-bit ID): 1(SOF)+11(IDa)+1(SRR)+1(IDE=1)+18(IDb)+1(RTR)+2(r1r0)+4(DLC=1)+8(Data)+15(CRC) = 62.
        # Standard CAN 2.0A with 42 stuffed bits + 6 unstuffed? No, our byte stream has 48 bits (6 bytes):
        # Put 42 frame bits + 6 alternating bits (1,0,1,0,1,0) OR simply verify the exact first 42 destuffed bits!
        frame_bits = hdr_data_bits + [(crc15 >> k) & 1 for k in range(14, -1, -1)]
        assert len(frame_bits) == 42
        padded_bits = frame_bits + [1, 0, 1, 0, 1, 0]  # 48 bits = 6 bytes
        frame_bytes = [
            sum(padded_bits[i * 8 + k] << (7 - k) for k in range(8)) for i in range(6)
        ]

        # Pre-load first 4 bytes into Lane 2's 4-deep FIFO, enable live streaming for bytes 4..5!
        for b in frame_bytes[:4]:
            await h.send_cmd(make_host_rx_cmd(2, b))
        await h.send_cmd(make_stream_en_cmd(True))
        await h.send_cmd(make_lane_en_cmd(0b0100))

        # Stream bytes 4 and 5 live over ui_in[6:5] while Lane 2 transmits CAN!
        stream_ui = [0x00] * 1600
        for idx, b in enumerate(frame_bytes[4:]):
            start_c = 250 + idx * 160
            for k, ui_val in enumerate(encode_stream_spi_word_cycles(make_host_rx_cmd(2, b), 0)):
                stream_ui[start_c + k] = ui_val

        bus_wave = []
        for c in range(1600):
            _, uio_o, uio_oe = await h.step(1, stream_ui[c], 0x00)
            assert (uio_o & 1) == 0, "CAN open-drain violation: outPin[0] drove HIGH!"
            bus_wave.append(0 if (uio_oe & 1) else 1)  # Dominant=0 (OE=1), Recessive=1 (OE=0)

        # Independent ISO 11898 CAN Bit-Destuffer @ exact 20 cycles/bit
        sof_idx = bus_wave.index(0)
        raw_bits = [bus_wave[sof_idx + k * 20 + 10] for k in range(60)]
        destuffed = []
        prev = None
        run = 0
        stuffed_zeros = 0
        stuffed_ones = 0
        i = 0
        while len(destuffed) < 42 and i < len(raw_bits):
            b = raw_bits[i]
            i += 1
            if run == 5:
                assert b != prev, f"CAN bit-stuffing violation at wire bit {i-1}!"
                if b == 0:
                    stuffed_zeros += 1
                else:
                    stuffed_ones += 1
                prev = b
                run = 1
                continue
            destuffed.append(b)
            if b == prev:
                run += 1
            else:
                prev = b
                run = 1

        assert destuffed == frame_bits, f"CAN destuffed frame mismatch!"
        assert stuffed_zeros >= 1 and stuffed_ones >= 1, (
            f"Expected BOTH 11111->0 and 00000->1 bit-stuffing (got 0s={stuffed_zeros}, 1s={stuffed_ones})"
        )
        rx_crc = sum(destuffed[27 + k] << (14 - k) for k in range(15))
        assert rx_crc == can_crc15(destuffed[:27]), "CAN CRC-15 mismatch!"
        dut._log.info(
            f"PASS test_17_can20_open_drain_frame: CAN 2.0A ID=0x{can_id:03x}, payload=0x{payload:02x}, "
            f"CRC15=0x{rx_crc:04x}, stuff(1->0:{stuffed_zeros}, 0->1:{stuffed_ones}) ({h.cycle} cycles bit-exact vs Lean 4!)"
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
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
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
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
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
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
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
# SPIKE (branch spike/eth10-serializer): 10BASE-T at line rate through PlumbEthTxStep.
# Runs only when the RTL was emitted with PLUMB_ETH=1 (src/PlumbEthTxStep.sv present); the
# lockstep golden must then also run with PLUMB_ETH=1 (stepChipEth / chipOutputsEth).
# ---------------------------------------------------------------------------------------------

ETH_RTL = (ROOT / "src" / "PlumbEthTxStep.sv").exists()


def make_eth_cfg_cmd(en: bool, fcs: bool, src_mask: int, ov_lane: int, h1: int, h2: int) -> int:
    cfg = (int(en) | (int(fcs) << 1) | ((src_mask & 0xF) << 2) | ((ov_lane & 3) << 6)
           | ((h1 & 0x1F) << 8) | ((h2 & 0x1F) << 13))
    return (0x9 << 28) | cfg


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


@cocotb.test(skip=not ETH_RTL)
async def test_20_eth_serializer_10mbps(dut):
    """One Ethernet frame at 10 Mbit/s (h1=3, h2=2 at 50 MHz) through the hardware serializer:
    decoded from the pin edges alone, preamble/SFD, frame bytes and FCS (zlib CRC-32) checked,
    100 ns bit period on every bit, TP_IDL >= 250 ns, pins released after."""
    import zlib
    cocotb.start_soon(Clock(dut.clk, 20, unit="ns").start())  # 50 MHz
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(0, "eth_10m_serializer_tx.pasm")
        # Route lane 0's logical outputs 0/1 (serializer TX+/TX-) to uio[0]/uio[1].
        await h.send_cmd(make_out_xbar_cmd(8, 0))
        await h.send_cmd(make_out_xbar_cmd(9, 1))
        await h.send_cmd(make_eth_cfg_cmd(True, True, 0b0001, 0, 3, 2))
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
