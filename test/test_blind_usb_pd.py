"""
Blind trial: USB Power Delivery source (implementer's own test).

Lanes 1, 2, 3 run `blind_usb_power_delivery_sop.pasm`, `_phy.pasm` and `blind_usb_power_delivery.pasm`
(see docs/blind-trial/usb_power_delivery/INTERFACE.md). The test streams PD messages into lane 3,
runs the chip in lockstep with the Lean golden model, and decodes CC (uio[0]) with an independent
BMC / 4b5b / CRC-32 decoder written from the USB PD 3.0 specification (chapter 5).
"""

from __future__ import annotations

import zlib
from typing import List, Tuple

import cocotb
from cocotb.clock import Clock

from test_plumb import (
    LockstepHarness,
    encode_stream_spi_word_cycles,
    make_host_rx_cmd,
    make_in_xbar_cmd,
    make_lane_en_cmd,
    make_stream_en_cmd,
)

UI = 166            # cycles per bit at 50 MHz (301.2 kbit/s)
HALF = 83
FIRST_EDGE = 34     # cycles from the first run cycle to the first Preamble edge (INTERFACE.md)

# USB PD 3.0 Table 5-1, 5b symbol written c4..c0; c0 is sent first.
ENC4B5B = [0x1E, 0x09, 0x14, 0x15, 0x0A, 0x0B, 0x0E, 0x0F,
           0x12, 0x13, 0x16, 0x17, 0x1A, 0x1B, 0x1C, 0x1D]
DEC5B4B = {c: n for n, c in enumerate(ENC4B5B)}
SYNC1, SYNC2, SYNC3, RST1, RST2, EOP = 0x18, 0x11, 0x06, 0x07, 0x19, 0x0D


def pd_header(msg_type: int, ndo: int, msg_id: int, power_role: int = 1, data_role: int = 1,
              spec_rev: int = 2) -> int:
    return (msg_type & 0x1F) | (data_role << 5) | (spec_rev << 6) | (power_role << 8) \
        | ((msg_id & 7) << 9) | ((ndo & 7) << 12)


def fixed_pdo(mv: int, ma: int) -> int:
    return ((mv // 50) << 10) | (ma // 10)


def source_caps(pdos: List[int], msg_id: int) -> bytes:
    hdr = pd_header(1, len(pdos), msg_id)
    out = hdr.to_bytes(2, "little")
    for p in pdos:
        out += p.to_bytes(4, "little")
    return out


def wire_bits(msg: bytes) -> List[int]:
    """Reference bit sequence: Preamble, SOP, 4b5b(msg + CRC-32), EOP."""
    bits = [i & 1 for i in range(64)]
    syms = [SYNC1, SYNC1, SYNC1, SYNC2]
    crc = zlib.crc32(msg).to_bytes(4, "little")
    for b in msg + crc:
        syms += [ENC4B5B[b & 0xF], ENC4B5B[b >> 4]]
    syms.append(EOP)
    for s in syms:
        bits += [(s >> k) & 1 for k in range(5)]
    return bits


def bmc_decode(trace: List[Tuple[int, int]]) -> dict:
    """Independent BMC receiver on the recorded CC pad: trace[t] = (oe, level).
    Checks every edge is on the half-bit grid of the first edge, decodes the bits (a 1 has an edge
    at mid-bit), then finds the trailing edge, and the release."""
    drive = next(t for t, (oe, _) in enumerate(trace) if oe)
    assert trace[drive][1] == 0, "the transmitter must start by driving CC low"
    lvl = [v if oe else None for oe, v in trace]
    t0 = next(t for t in range(drive + 1, len(trace)) if lvl[t] != lvl[t - 1])
    release = next(t for t in range(t0, len(trace)) if lvl[t] is None)
    edges = [t for t in range(t0, release) if lvl[t] != lvl[t - 1]]
    for t in edges:
        assert (t - t0) % HALF == 0, f"edge at cycle {t} is off the {HALF}-cycle half-bit grid"
    es = set(edges)
    bits = []
    k = 0
    while t0 + UI * (k + 1) < release and (t0 + UI * (k + 1)) in es:
        bits.append(1 if t0 + UI * k + HALF in es else 0)
        k += 1
    # The frame ends with the EOP symbol; when CC ends high it falls again 1 UI after the
    # trailing edge, which a bit-level decoder sees as one more 0: cut at the EOP.
    k = 64
    while k + 5 <= len(bits) and sum(bits[k + i] << i for i in range(5)) != EOP:
        k += 5
    assert k + 5 <= len(bits), "no EOP symbol"
    k += 5
    bits = bits[:k]
    trailing = t0 + UI * k  # start edge of the "next bit": the trailing edge
    assert trailing in es, "no trailing edge"
    after = [t for t in edges if t > trailing]
    if lvl[trailing] == 1:  # high after the trailing edge: 1 UI high, then low
        assert after == [trailing + UI], f"after a rising trailing edge expected one fall at +1 UI, got {after}"
        low_from = trailing + UI
    else:
        assert after == [], f"edges after a falling trailing edge: {after}"
        low_from = trailing
    hold = release - low_from
    assert 50 <= hold, f"CC low for only {hold} cycles before release (tHoldLowBMC 1 us)"
    assert release - trailing <= 23 * 50, "released after more than tEndDriveBMC (23 us)"
    return {"level": lvl[trailing], "drive": drive, "t0": t0, "bits": bits, "release": release, "trailing": trailing,
            "hold": hold}


def pd_parse(bits: List[int]) -> bytes:
    pre = bits[:64]
    assert pre == [i & 1 for i in range(64)], f"bad Preamble {pre}"
    rest = bits[64:]
    assert len(rest) % 5 == 0, f"{len(rest)} bits after the Preamble is not whole symbols"
    syms = [sum(rest[i + k] << k for k in range(5)) for i in range(0, len(rest), 5)]
    assert syms[:4] == [SYNC1, SYNC1, SYNC1, SYNC2], f"bad SOP {[hex(s) for s in syms[:4]]}"
    assert syms[-1] == EOP, f"last symbol {syms[-1]:#x} is not EOP"
    data = syms[4:-1]
    assert len(data) % 2 == 0
    nib = [DEC5B4B[s] for s in data]
    raw = bytes(nib[i] | (nib[i + 1] << 4) for i in range(0, len(nib), 2))
    payload, crc = raw[:-4], raw[-4:]
    assert int.from_bytes(crc, "little") == zlib.crc32(payload), "CRC-32 mismatch"
    # PD 5.6.2: residual over data + CRC is C704DD7B (non-reflected form); in reflected zlib
    # form the check is crc32(data + crc) == 0x2144DF1C.
    assert zlib.crc32(raw) == 0x2144DF1C
    return payload


def schedule(msg: bytes, start: int, cycles: int) -> List[int]:
    """Host stream for lane 3: bytes 3.. of the message pushed live (stream_en), byte k at
    FIRST_EDGE + UI * (83 + 10 * k - 15) cycles after the lanes start (INTERFACE.md window)."""
    ui = [0x00] * cycles
    for k in range(3, len(msg)):
        at = start + FIRST_EDGE + UI * (83 + 10 * k - 15)
        for j, v in enumerate(encode_stream_spi_word_cycles(make_host_rx_cmd(3, msg[k]), 0)):
            ui[at + j] = v
    return ui


async def send_frame(h, msg: bytes, first: bool) -> dict:
    for b in [len(msg)] + list(msg[:3]):
        await h.send_cmd(make_host_rx_cmd(3, b))
    if first:
        await h.send_cmd(make_stream_en_cmd(True))
        await h.send_cmd(make_lane_en_cmd(0b1110))
    cycles = FIRST_EDGE + UI * (84 + 10 * len(msg) + 45 + 3) + 400
    ui = schedule(msg, 0, cycles)
    trace = []
    for c in range(cycles):
        _, uio_o, uio_oe = await h.step(1, ui[c], 0x00)
        assert (uio_oe & 0xFE) == 0, f"only uio[0] may be driven, uio_oe=0x{uio_oe:02x}"
        trace.append((uio_oe & 1, uio_o & 1))
    assert not trace[-1][0], "CC still driven at the end of the window"
    d = bmc_decode(trace)
    assert FIRST_EDGE <= d["t0"] <= FIRST_EDGE + 2, f"first edge at cycle {d['t0']}, INTERFACE.md says {FIRST_EDGE}..{FIRST_EDGE + 2}"
    ref = wire_bits(msg)
    if d["bits"] != ref:
        i = next((i for i, (a, b) in enumerate(zip(d["bits"], ref)) if a != b), min(len(ref), len(d["bits"])))
        raise AssertionError(f"wire bits differ from the reference encoder at bit {i} "
                             f"(got {len(d['bits'])} bits, expected {len(ref)}): "
                             f"got {d['bits'][i - 5:i + 15]} expected {ref[i - 5:i + 15]}")
    d["payload"] = pd_parse(d["bits"])
    return d


@cocotb.test()
async def test_blind_usb_pd_source_caps(dut):
    """Three PD messages back to back: Source_Capabilities with 1 PDO (6 bytes), with 4 PDOs
    (18 bytes, streamed), and a GoodCRC header (the spec's Appendix A example, CRC 2FC51328).
    Exact BMC timing, Preamble, SOP, 4b5b, CRC-32, EOP, trailing edge and release; HOST_TX of
    lane 2 counts the frames."""
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(1, "blind_usb_power_delivery_sop.pasm")
        await h.load_pasm(2, "blind_usb_power_delivery_phy.pasm")
        await h.load_pasm(3, "blind_usb_power_delivery.pasm")
        msgs = [
            source_caps([fixed_pdo(5000, 3000)], 0),
            source_caps([fixed_pdo(5000, 3000), fixed_pdo(9000, 3000), fixed_pdo(15000, 3000),
                         fixed_pdo(20000, 2250) | (1 << 26) | (1 << 25)], 1),
            bytes([0x01, 0x01]),   # PD 3.0 Appendix A: header 0101h, CRC-32 2FC51328h
        ]
        assert zlib.crc32(msgs[2]) == 0x2FC51328
        for i, m in enumerate(msgs):
            d = await send_frame(h, m, i == 0)
            assert d["payload"] == m
            dut._log.info(f"frame {i}: {m.hex()} ok, {len(d['bits'])} bits, drive {d['drive']}, t0 {d['t0']}, "
                          f"trailing {d['trailing']} level {d['level']}, release {d['release']}")
            assert d["t0"] - d["drive"] == 28, "CC driven low 28 cycles before the first edge"
            assert d["release"] - d["trailing"] == (104 if d["level"] == 0 else 268)
            assert await h.read_host_tx(2) == i + 1
        dut._log.info(f"PASS test_blind_usb_pd_source_caps ({h.cycle} cycles in lockstep with Lean)")
    finally:
        h.close()


def bmc_wave(bits: List[int], ui: int, start_level: int = 0) -> List[int]:
    """Far-end BMC transmitter: per-cycle CC levels for `bits` (half bits floor(ui/2)), with the
    driven low lead-in, the trailing edge, 1 UI high if needed, and a 60-cycle low hold."""
    half = ui // 2
    lvl = start_level
    w = [0] * 30  # drive low before the first edge
    lvl = 0
    for b in bits:
        lvl ^= 1
        if b:
            w += [lvl] * half
            lvl ^= 1
            w += [lvl] * (ui - half)
        else:
            w += [lvl] * ui
    lvl ^= 1  # trailing edge
    if lvl:
        w += [1] * ui
    w += [0] * 60
    return w


def goodcrc(msg_id: int) -> bytes:
    return pd_header(1, 0, msg_id, power_role=0, data_role=0).to_bytes(2, "little")


async def frame_with_reply(h, msg: bytes, reply: List[int], gap: int, idle: int, wait: int) -> int:
    """Send `msg` with GoodCRC reception requested; the far end mirrors our CC while we drive,
    leaves CC at `idle` otherwise, and starts `reply` (per-cycle levels) `gap` cycles after our
    release. Returns lane 0's HOST_TX."""
    await h.send_cmd(make_host_rx_cmd(1, 0x01))   # request GoodCRC reception for this frame
    for b in [len(msg)] + list(msg[:3]):
        await h.send_cmd(make_host_rx_cmd(3, b))
    cycles = FIRST_EDGE + UI * (84 + 10 * len(msg) + 45 + 3) + 400 + gap + len(reply) + wait
    ui = schedule(msg, 0, cycles)
    cc, drove, release = idle, False, None
    trace = []
    for c in range(cycles):
        if release is not None and 0 <= c - release - gap < len(reply):
            far = reply[c - release - gap]
        else:
            far = idle
        _, uio_o, uio_oe = await h.step(1, ui[c], (cc if drove else far) & 1)
        drove = bool(uio_oe & 1)
        cc = uio_o & 1
        trace.append((uio_oe & 1, cc))
        if drove:
            release = None
        elif release is None and c > FIRST_EDGE + 100:
            release = c
    d = bmc_decode(trace)
    assert d["bits"] == wire_bits(msg), "transmitted frame differs from the reference encoder"
    assert pd_parse(d["bits"]) == msg
    return await h.read_host_tx(0)


@cocotb.test()
async def test_blind_usb_pd_goodcrc(dut):
    """GoodCRC reception (lanes 0 and 1): the far end answers each Source_Capabilities with a
    GoodCRC carrying the MessageID, at 301, 329 and 272 kbit/s, with CC idle low or high
    between frames. A good reply reports header bits 11..8 = MessageID << 1; a reply with one
    flipped CRC bit, a reply cut before EOP, and no reply report 0xFF. The transmitted frames are
    still checked bit for bit."""
    cocotb.start_soon(Clock(dut.clk, 10, unit="ns").start())
    h = LockstepHarness(dut)
    try:
        await h.reset()
        await h.load_pasm(0, "blind_usb_power_delivery_rx.pasm")
        await h.load_pasm(1, "blind_usb_power_delivery_sop.pasm")
        await h.load_pasm(2, "blind_usb_power_delivery_phy.pasm")
        await h.load_pasm(3, "blind_usb_power_delivery.pasm")
        for pin in range(4):
            await h.send_cmd(make_in_xbar_cmd(4 + pin, 8))   # lane 1 inputs <- uio_in[0] (CC)
        await h.send_cmd(make_stream_en_cmd(True))
        await h.send_cmd(make_lane_en_cmd(0b1111))
        caps = [fixed_pdo(5000, 3000)]
        cases = [
            # (msg id, far-end UI, idle level, gap, reply bits modifier, expected HOST_TX)
            (0, 166, 0, 2000, None, 0x00),
            (1, 152, 1, 500, None, 0x02),
            (2, 184, 0, 9000, None, 0x04),
            (3, 166, 0, 2000, "crc", 0xFF),
            (4, 166, 1, 2000, "cut", 0xFF),
            (5, 166, 0, 0, "none", 0xFF),
            (7, 166, 0, 3000, None, 0x0E),
        ]
        for mid, ui_far, idle, gap, mod, want in cases:
            msg = source_caps(caps, mid)
            bits = wire_bits(goodcrc(mid))
            if mod == "crc":
                bits[64 + 20 + 30] ^= 1          # one bit inside the CRC symbols
            if mod == "cut":
                bits = bits[:-5]                 # no EOP
            reply = [] if mod == "none" else bmc_wave(bits, ui_far)
            wait = 60000 if mod == "none" else 3000
            got = await frame_with_reply(h, msg, reply, gap, idle, wait)
            dut._log.info(f"MessageID {mid}, far end UI {ui_far}, {mod or 'good'}: HOST_TX 0x{got:02x}")
            assert got == want, f"lane 0 reported 0x{got:02x}, expected 0x{want:02x}"
        dut._log.info(f"PASS test_blind_usb_pd_goodcrc ({h.cycle} cycles in lockstep with Lean)")
    finally:
        h.close()
