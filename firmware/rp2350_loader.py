"""
Plumb RP2350 (Raspberry Pi Pico 2 / Tiny Tapeout Demo Board) Host Program Loader

Works both on MicroPython (RP2350 / RP2040 Tiny Tapeout carrier board) and in
desktop Python for generating stimulus streams.

Pin wiring (default Tiny Tapeout ui_in mapping):
  - ui_in[7] = CFG_MODE (1 = host SPI config mode, 0 = run)
  - ui_in[6] = CFG_SCLK (rising-edge sampled inside Plumb clk)
  - ui_in[5] = CFG_MOSI (MSB-first 32-bit command frame)
"""

from typing import Iterable, List

def make_imem_cmd(lane: int, addr: int, inst: int) -> int:
    return (0x1 << 28) | ((lane & 0x3) << 24) | ((addr & 0x3F) << 16) | (inst & 0xFFFF)

def make_lane_en_cmd(mask: int) -> int:
    return (0x2 << 28) | (mask & 0xF)

def make_out_xbar_cmd(phys_out: int, log_src: int) -> int:
    return (0x3 << 28) | ((phys_out & 0xF) << 16) | (log_src & 0xF)

def make_in_xbar_cmd(log_in: int, phys_src: int) -> int:
    return (0x4 << 28) | ((log_in & 0xF) << 16) | (phys_src & 0xF)

def make_host_rx_cmd(lane: int, byte: int) -> int:
    return (0x5 << 28) | ((lane & 0x3) << 24) | (byte & 0xFF)

def make_soft_reset_cmd() -> int:
    return 0x6 << 28

def make_readback_lane_cmd(lane: int, status: bool = False) -> int:
    """`0x7`: select the lane whose byte `uo_out` shows in configuration mode. With `status`, it
    shows the lane's load-time checker status instead (`decode_status`)."""
    return (0x7 << 28) | (int(status) << 2) | (lane & 0x3)

def make_verify_override_cmd() -> int:
    """`0xA` with bit 0 set: debug override of the load-time checker. Lanes may then be enabled
    without a verified program. Sticky until reset; shown as bit 6 of every status readback."""
    return (0xA << 28) | 1

def decode_status(byte: int) -> dict:
    """Status readback byte `{verified, override, addr[5:0]}`: `addr` is the last word of the
    program if verified, else the offending word (out-of-order or reserved word, the jump whose
    target is past the end, or the last word when it is not an unconditional `JMP`)."""
    return {"verified": bool(byte & 0x80), "override": bool(byte & 0x40), "addr": byte & 0x3F}

def make_stream_en_cmd(enable: bool) -> int:
    return (0x8 << 28) | (1 if enable else 0)

def make_eth_tx_cmd(enable: bool, fcs: bool = True, src_mask: int = 0b0001, ov_lane: int = 0,
                    h1: int = 3, h2: int = 2) -> int:
    """`0x9`: configure the 10BASE-T transmit serializer. Bytes from the `HOST_TX` of the lanes in
    `src_mask` are framed (preamble/SFD, FCS if `fcs`) and Manchester-coded onto logical outputs
    0 (TX+) and 1 (TX-) of lane `ov_lane`; half-bits last `h1` then `h2` cycles (3/2 at 50 MHz is
    10 Mbit/s, 2/2 at 40 MHz). Takes effect in configuration mode; resets the frame state."""
    cfg = (int(enable) | (int(fcs) << 1) | ((src_mask & 0xF) << 2) | ((ov_lane & 3) << 6)
           | ((h1 & 0x1F) << 8) | ((h2 & 0x1F) << 13))
    return (0x9 << 28) | cfg


def encode_spi_word_cycles(word: int) -> List[int]:
    """
    Generate the exact sequence of `ui_in` bytes to shift a 32-bit command word
    into `tt_um_plumb` over `ui_in[7:5]` (2 clock cycles per bit = 64 cycles/word).
    """
    cycles: List[int] = []
    for bit_idx in range(31, -1, -1):
        mosi = (word >> bit_idx) & 1
        # SCLK=0 setup cycle, then SCLK=1 rising-edge sample cycle (CFG_MODE=1)
        cycles.append(0x80 | (mosi << 5))
        cycles.append(0xC0 | (mosi << 5))
    return cycles


def encode_stream_spi_word_cycles(word: int, base_ui: int = 0) -> List[int]:
    """
    Generate the exact `ui_in` sequence to stream a 32-bit `HOST_RX` (0x5) push
    over `ui_in[6:5]` WHILE `CFG_MODE = ui_in[7] = 0` (non-halting live run mode!).
    """
    cycles: List[int] = []
    lo5 = base_ui & 0x1F
    for bit_idx in range(31, -1, -1):
        mosi = (word >> bit_idx) & 1
        cycles.append(lo5 | (mosi << 5))
        cycles.append(lo5 | 0x40 | (mosi << 5))
    return cycles


class RP2350PlumbLoader:
    """
    MicroPython driver for loading Plumb firmware from a Raspberry Pi Pico 2 / TT demo board.
    Pass `machine.Pin` objects for `cfg_mode`, `cfg_sclk`, `cfg_mosi` (and optional `rst_n`).
    """

    def __init__(self, pin_cfg_mode, pin_cfg_sclk, pin_cfg_mosi, pin_rst_n=None):
        self.cfg_mode = pin_cfg_mode
        self.cfg_sclk = pin_cfg_sclk
        self.cfg_mosi = pin_cfg_mosi
        self.rst_n = pin_rst_n

    def hard_reset(self) -> None:
        if self.rst_n is not None:
            self.rst_n.value(0)
            self.cfg_mode.value(0)
            self.cfg_sclk.value(0)
            self.cfg_mosi.value(0)
            self.rst_n.value(1)

    def send_cmd(self, word: int) -> None:
        self.cfg_mode.value(1)
        self.cfg_sclk.value(0)
        for bit_idx in range(31, -1, -1):
            self.cfg_mosi.value((word >> bit_idx) & 1)
            self.cfg_sclk.value(1)
            self.cfg_sclk.value(0)

    def load_program(self, lane: int, words: Iterable[int]) -> None:
        for addr, inst in enumerate(words):
            self.send_cmd(make_imem_cmd(lane, addr, inst))

    def start_lanes(self, lane_mask: int) -> None:
        self.send_cmd(make_soft_reset_cmd())
        self.send_cmd(make_lane_en_cmd(lane_mask))
        self.cfg_mode.value(0)
