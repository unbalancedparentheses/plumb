"""USB Power Delivery physical-layer constants, written from the public USB PD specification
(Rev 2.0 / 3.x, chapter 5: Physical Layer, BMC signalling) for the blind-trial checker.

Nothing here comes from the implementer's firmware. Times are in chip cycles of 20 ns (50 MHz).
"""

from __future__ import annotations

from typing import Dict, List, Optional, Sequence, Tuple

CYCLE_NS = 20

# --- Timing (PD spec, BMC common parameters) -------------------------------------------------
# fBitRate 270..330 kbit/s, tUnitInterval 3.03..3.70 us.
UI_MIN = 3030 / CYCLE_NS  # 151.5 cycles
UI_MAX = 3700 / CYCLE_NS  # 185.0 cycles
UI_NOM = 3333.3 / CYCLE_NS  # 166.7 cycles (300 kbit/s)
# Half of a unit interval (the two halves of a BMC '1'). The spec gives no separate duty-cycle
# number for the digital level; the checker requires each half to lie in half the UI range.
HALF_MIN = UI_MIN / 2  # 75.75
HALF_MAX = UI_MAX / 2  # 92.5
T_START_DRIVE = 1000 // CYCLE_NS  # |tStartDrive| <= 1 us: start driving within 1 us of bit 0
T_HOLD_LOW_MIN = 1000 // CYCLE_NS  # tHoldLowBMC >= 1 us after the final high-to-low edge
T_HOLD_LOW_MAX = 23000 // CYCLE_NS  # tHoldLowBMC <= 23 us
T_END_DRIVE_MAX = 23000 // CYCLE_NS  # tEndDriveBMC <= 23 us after the end of the last bit
T_INTERFRAME_GAP = 25000 // CYCLE_NS  # tInterFrameGap >= 25 us (end of last bit -> next preamble)
T_TRANSMIT_MAX = 195000 // CYCLE_NS  # tTransmit: GoodCRC preamble start <= 195 us after EOP
T_RECEIVE_MIN = 900000 // CYCLE_NS  # tReceive 0.9..1.1 ms: source waits this long for GoodCRC
T_RECEIVE_MAX = 1100000 // CYCLE_NS

PREAMBLE_BITS = 64  # alternating, starting with 0 and ending with 1

# --- 4b5b (Table 5-1). Values written c4..c0; each symbol is sent c0 first. --------------------
DATA_5B: List[int] = [
    0b11110, 0b01001, 0b10100, 0b10101, 0b01010, 0b01011, 0b01110, 0b01111,
    0b10010, 0b10011, 0b10110, 0b10111, 0b11010, 0b11011, 0b11100, 0b11101,
]
SYNC1 = 0b11000
SYNC2 = 0b10001
SYNC3 = 0b00110
RST1 = 0b00111
RST2 = 0b11001
EOP = 0b01101
KCODES: Dict[int, str] = {
    SYNC1: "Sync-1", SYNC2: "Sync-2", SYNC3: "Sync-3",
    RST1: "RST-1", RST2: "RST-2", EOP: "EOP",
}
DECODE_5B: Dict[int, int] = {code: nib for nib, code in enumerate(DATA_5B)}

ORDERED_SETS: Dict[Tuple[int, int, int, int], str] = {
    (SYNC1, SYNC1, SYNC1, SYNC2): "SOP",
    (SYNC1, SYNC1, SYNC3, SYNC3): "SOP'",
    (SYNC1, SYNC3, SYNC1, SYNC3): "SOP''",
    (SYNC1, RST2, RST2, SYNC3): "SOP'_Debug",
    (SYNC1, RST2, SYNC3, SYNC2): "SOP''_Debug",
    (RST1, RST1, RST1, RST2): "Hard Reset",
    (RST1, SYNC1, RST1, SYNC3): "Cable Reset",
}
SOP_SET = (SYNC1, SYNC1, SYNC1, SYNC2)


def sym_bits(code: int) -> List[int]:
    """The 5 wire bits of a symbol, in transmission order (c0 first)."""
    return [(code >> i) & 1 for i in range(5)]


def bits_sym(bits: Sequence[int]) -> int:
    return sum((b & 1) << i for i, b in enumerate(bits))


def describe_5b(code: int) -> str:
    if code in DECODE_5B:
        return f"data {DECODE_5B[code]:X}"
    if code in KCODES:
        return KCODES[code]
    return f"invalid 5b {code:05b}"


# --- CRC-32 (spec 5.6.2): x^32+x^26+x^23+x^22+x^16+x^12+x^11+x^10+x^8+x^7+x^5+x^4+x^2+x+1 ----
CRC_POLY = 0x04C11DB7
CRC_INIT = 0xFFFFFFFF
CRC_RESIDUAL = 0xC704DD7B  # register value after a frame plus its correct CRC


def crc32_register(data: bytes, init: int = CRC_INIT) -> int:
    """Bit-serial CRC register as the spec draws it: bits fed in wire order (each byte LSB
    first), shifting towards bit 31, polynomial 04C11DB7, no reflection of the register."""
    crc = init
    for byte in data:
        for i in range(8):
            fb = ((crc >> 31) & 1) ^ ((byte >> i) & 1)
            crc = (crc << 1) & 0xFFFFFFFF
            if fb:
                crc ^= CRC_POLY
    return crc


def pd_crc32(data: bytes) -> int:
    """The CRC value whose bit 0 is sent first: the register complemented, then bit-reversed
    (the spec sends the register's bit 31 first). Sent as 4 bytes, least significant first."""
    reg = crc32_register(data) ^ 0xFFFFFFFF
    return int(f"{reg:032b}"[::-1], 2)


def crc_bytes(data: bytes) -> bytes:
    return pd_crc32(data).to_bytes(4, "little")


# --- Message header (spec 6.2.1.1) ------------------------------------------------------------
CONTROL_TYPES = {
    1: "GoodCRC", 2: "GotoMin", 3: "Accept", 4: "Reject", 5: "Ping", 6: "PS_RDY",
    7: "Get_Source_Cap", 8: "Get_Sink_Cap", 9: "DR_Swap", 10: "PR_Swap", 11: "VCONN_Swap",
    12: "Wait", 13: "Soft_Reset", 14: "Data_Reset", 15: "Data_Reset_Complete",
    16: "Not_Supported", 17: "Get_Source_Cap_Extended", 18: "Get_Status", 19: "FR_Swap",
    20: "Get_PPS_Status", 21: "Get_Country_Codes", 22: "Get_Sink_Cap_Extended",
    23: "Get_Source_Info", 24: "Get_Revision",
}
DATA_TYPES = {
    1: "Source_Capabilities", 2: "Request", 3: "BIST", 4: "Sink_Capabilities",
    5: "Battery_Status", 6: "Alert", 7: "Get_Country_Info", 8: "Enter_USB", 9: "EPR_Request",
    10: "EPR_Mode", 11: "Source_Info", 12: "Revision", 15: "Vendor_Defined",
}


def make_header(msg_type: int, ndo: int, msg_id: int, power_role: int, data_role: int,
                spec_rev: int = 0b10, extended: int = 0) -> int:
    return ((msg_type & 0x1F) | ((data_role & 1) << 5) | ((spec_rev & 3) << 6)
            | ((power_role & 1) << 8) | ((msg_id & 7) << 9) | ((ndo & 7) << 12)
            | ((extended & 1) << 15))


def parse_header(h: int) -> dict:
    return {
        "type": h & 0x1F, "data_role": (h >> 5) & 1, "spec_rev": (h >> 6) & 3,
        "power_role": (h >> 8) & 1, "msg_id": (h >> 9) & 7, "ndo": (h >> 12) & 7,
        "extended": (h >> 15) & 1,
    }


def message_bytes(header: int, objects: Sequence[int] = ()) -> bytes:
    out = header.to_bytes(2, "little")
    for o in objects:
        out += (o & 0xFFFFFFFF).to_bytes(4, "little")
    return out


def fixed_pdo(mv: int, ma: int, *, dual_role_power: int = 0, usb_suspend: int = 0,
              unconstrained: int = 0, usb_comm: int = 0, dual_role_data: int = 0) -> int:
    """Fixed Supply PDO, source (spec 6.4.1.2.2): B31..30 = 00, voltage in 50 mV (B19..10),
    maximum current in 10 mA (B9..0)."""
    return ((dual_role_power << 29) | (usb_suspend << 28) | (unconstrained << 27)
            | (usb_comm << 26) | (dual_role_data << 25)
            | (((mv // 50) & 0x3FF) << 10) | ((ma // 10) & 0x3FF))


def variable_pdo(max_mv: int, min_mv: int, ma: int) -> int:
    return (0b10 << 30) | (((max_mv // 50) & 0x3FF) << 20) | (((min_mv // 50) & 0x3FF) << 10) | ((ma // 10) & 0x3FF)


def battery_pdo(max_mv: int, min_mv: int, mw: int) -> int:
    return (0b01 << 30) | (((max_mv // 50) & 0x3FF) << 20) | (((min_mv // 50) & 0x3FF) << 10) | ((mw // 250) & 0x3FF)


def pps_apdo(max_mv: int, min_mv: int, ma: int) -> int:
    """Programmable Power Supply APDO: B31..30 = 11, B29..28 = 00, max voltage in 100 mV
    (B24..17), min voltage in 100 mV (B15..8), max current in 50 mA (B6..0)."""
    return ((0b11 << 30) | (((max_mv // 100) & 0xFF) << 17) | (((min_mv // 100) & 0xFF) << 8)
            | ((ma // 50) & 0x7F))


def check_source_caps(pdos: Sequence[int]) -> List[str]:
    """Content rules for Source_Capabilities (spec 6.4.1): 1..7 PDOs, the first one the vSafe5V
    Fixed Supply, Fixed Supply PDOs in increasing voltage, and PDO types grouped in the order
    Fixed, Battery, Variable, APDO."""
    errs: List[str] = []
    if not 1 <= len(pdos) <= 7:
        errs.append(f"Source_Capabilities with {len(pdos)} PDOs (1..7 allowed)")
        return errs
    first = pdos[0]
    if (first >> 30) != 0 or ((first >> 10) & 0x3FF) != 100:
        errs.append(f"first PDO 0x{first:08x} is not the vSafe5V Fixed Supply PDO")
    order = {0: 0, 1: 1, 2: 2, 3: 3}  # fixed, battery, variable, augmented
    last_kind, last_fixed_mv = -1, 0
    for i, p in enumerate(pdos):
        kind = order[p >> 30]
        if kind < last_kind:
            errs.append(f"PDO {i + 1} (type {p >> 30:02b}) out of order")
        last_kind = max(last_kind, kind)
        if kind == 0:
            mv = ((p >> 10) & 0x3FF) * 50
            if mv <= last_fixed_mv and i > 0:
                errs.append(f"Fixed PDO {i + 1} ({mv} mV) not above the previous one")
            last_fixed_mv = mv
    return errs


def full_frame_symbols(msg: bytes, crc: Optional[bytes] = None) -> List[int]:
    """Symbols after the SOP: each byte low nibble then high nibble, then CRC, then EOP."""
    crc = crc_bytes(msg) if crc is None else crc
    out: List[int] = []
    for b in bytes(msg) + bytes(crc):
        out += [DATA_5B[b & 0xF], DATA_5B[b >> 4]]
    out.append(EOP)
    return out
