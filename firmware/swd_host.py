"""
Host-side sequencing for `firmware/programs/swd_host.pasm` (ARM Serial Wire Debug host).

The lane does the bit-level work (clocking, turnaround, sampling); this module builds the byte
streams the host pushes into the lane's HOST_RX FIFO and decodes what the lane publishes.
Pure Python, no dependencies: usable from the cocotb test and from MicroPython on the RP2350.

Command stream understood by the lane:
  n (1..255), then n bytes   clock out 8*n bits LSB first with SWDIO driven
  0, request                 read transaction; the lane publishes ACK<<5, and if ACK is OK,
                             after each token byte: data byte 0..3, then parity status (bit 7)

All SWD bit sequences are LSB first. Constants are from ARM IHI 0031 (ADIv5.2) and the RP2040
datasheet (section 2.3.4, "SWD port"); see the comments on each.
"""

from typing import List, Sequence, Tuple

# Line reset: at least 50 SWCLK cycles with SWDIO high (56 here).
LINE_RESET = [0xFF] * 7

# SWD-to-Dormant: line reset then the 16-bit sequence 0xE3BC, LSB first.
SWD_TO_DORMANT = [0xBC, 0xE3]

# 128-bit selection alert, LSB first: 0x19BC0EA2_E3DDAFE9_86852D95_6209F392.
SELECTION_ALERT = [
    0x92, 0xF3, 0x09, 0x62, 0x95, 0x2D, 0x85, 0x86,
    0xE9, 0xAF, 0xDD, 0xE3, 0xA2, 0x0E, 0xBC, 0x19,
]
SELECTION_ALERT_VALUE = 0x19BC0EA2E3DDAFE986852D956209F392

# SW-DP activation code (ARM CoreSight SW-DP), 8 bits LSB first.
SWD_ACTIVATION_CODE = 0x1A

# Dormant-to-SWD: >= 8 cycles high, selection alert, 4 cycles low, activation code 0x1A,
# 4 cycles high (the same bytes OpenOCD sends).
DORMANT_TO_SWD = [0xFF] + SELECTION_ALERT + [0xA0, 0xF1]

# RP2040 multidrop TARGETSEL values (TARGETID 0x01002927 with TINSTANCE in bits 31:28).
RP2040_TARGETSEL_CORE0 = 0x01002927
RP2040_TARGETSEL_CORE1 = 0x11002927
RP2040_TARGETSEL_RESCUE = 0xF1002927
RP2040_DPIDR = 0x0BC12477

ACK_OK, ACK_WAIT, ACK_FAULT = 0b001, 0b010, 0b100


def parity32(v: int) -> int:
    return bin(v & 0xFFFFFFFF).count("1") & 1


def request(ap: bool, read: bool, addr: int) -> int:
    """SWD packet request byte: start, APnDP, RnW, A[2:3], parity, stop, park (LSB first)."""
    a2 = (addr >> 2) & 1
    a3 = (addr >> 3) & 1
    apndp = 1 if ap else 0
    rnw = 1 if read else 0
    par = apndp ^ rnw ^ a2 ^ a3
    return 1 | (apndp << 1) | (rnw << 2) | (a2 << 3) | (a3 << 4) | (par << 5) | (0 << 6) | (1 << 7)


DPIDR_READ = request(ap=False, read=True, addr=0x0)       # 0xA5
TARGETSEL_WRITE = request(ap=False, read=False, addr=0xC)  # 0x99


def bits_to_bytes(bits: Sequence[int]) -> List[int]:
    """Pack bits (first-sent first) into LSB-first bytes; the length must be a multiple of 8."""
    assert len(bits) % 8 == 0, "pad the bit sequence to whole bytes"
    return [sum((bits[8 * i + k] & 1) << k for k in range(8)) for i in range(len(bits) // 8)]


def targetsel_bits(value: int) -> List[int]:
    """TARGETSEL write, host-driven end to end: request, 5 cycles for turnaround + ACK +
    turnaround (no target drives ACK for TARGETSEL; the lane holds SWDIO high, the level the
    pull-up gives a released line), 32 data bits, parity, then 2 idle cycles (SWDIO low).
    48 bits = 6 bytes."""
    bits = [(TARGETSEL_WRITE >> k) & 1 for k in range(8)]
    bits += [1] * 5
    bits += [(value >> k) & 1 for k in range(32)]
    bits += [parity32(value)]
    bits += [0, 0]
    return bits


def raw_write(data: Sequence[int]) -> List[int]:
    """Command bytes that clock `data` out (split into commands of at most 255 bytes)."""
    out: List[int] = []
    data = list(data)
    for i in range(0, len(data), 255):
        chunk = data[i:i + 255]
        out += [len(chunk)] + chunk
    return out


def connect_sequence(targetsel: int = RP2040_TARGETSEL_CORE0, multidrop: bool = True) -> List[int]:
    """Bytes clocked out before the first DPIDR read: line reset, SWD-to-dormant (so a target
    already in SWD state goes dormant too), dormant-to-SWD, line reset, idle, then TARGETSEL
    (multidrop targets such as the RP2040 only)."""
    seq = LINE_RESET + SWD_TO_DORMANT + DORMANT_TO_SWD + LINE_RESET + [0x00]
    if multidrop:
        seq += bits_to_bytes(targetsel_bits(targetsel))
    return seq


def read_command(req: int) -> List[int]:
    return [0x00, req & 0xFF]


def decode_ack(published: int) -> int:
    """The lane publishes the 3 ACK bits in bits 7:5."""
    return (published >> 5) & 0x7


def decode_read(data_bytes: Sequence[int], status: int) -> Tuple[int, bool]:
    """Value and parity check from the 4 published data bytes and the parity status byte."""
    value = sum((b & 0xFF) << (8 * i) for i, b in enumerate(data_bytes))
    parity_bit = (status >> 7) & 1
    return value, parity_bit == parity32(value)
