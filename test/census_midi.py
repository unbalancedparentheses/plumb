"""Census: MIDI 1.0 OUT (`midi_tx.pasm`) against an independent MIDI receiver."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import bit, boot, push_schedule, run, uart_decode

MIDI_BIT = 1600  # 50 MHz / 31,250 baud


def midi_parse(data: List[int]) -> List[tuple]:
    """Independent MIDI 1.0 channel-message parser (with running status)."""
    lens = {0x8: 2, 0x9: 2, 0xA: 2, 0xB: 2, 0xC: 1, 0xD: 1, 0xE: 2}
    out, status, args = [], None, []
    for b in data:
        if b & 0x80:
            status, args = b, []
            continue
        assert status is not None, f"data byte 0x{b:02x} without a status byte"
        args.append(b)
        if len(args) == lens[status >> 4]:
            out.append((status >> 4, (status & 0xF) + 1, *args))
            args = []
    return out


@cocotb.test()
async def test_census_midi(dut):
    """MIDI OUT: Note On, Note Off by running status (Note On, velocity 0), Control Change,
    Program Change on channel 6. Checks 32 us bits exactly on the grid, 8N1, bytes back to back
    while the FIFO has data, and the parsed messages."""
    msgs = [0x90, 0x3C, 0x64, 0x3C, 0x00, 0xB0, 0x07, 0x7F, 0xC5, 0x0A]
    h = await boot(dut, {0: "midi_tx"}, host={0: msgs[:4]}, stream=True)
    try:
        tr = await run(h, 10 * 10 * MIDI_BIT + 3000, pushes=push_schedule(0, msgs[4:], 1000, 10 * MIDI_BIT))
        frames = uart_decode(bit(tr, "uo", 0), MIDI_BIT)
        got = [f["value"] for f in frames]
        assert got == msgs, f"MIDI bytes {[hex(b) for b in got]}"
        gaps = {b["t"] - a["t"] for a, b in zip(frames, frames[1:])}
        assert gaps == {10 * MIDI_BIT}, f"byte spacing {gaps} cycles (10 bits = 16000)"
        parsed = midi_parse(got)
        assert parsed == [(0x9, 1, 0x3C, 0x64), (0x9, 1, 0x3C, 0x00), (0xB, 1, 0x07, 0x7F), (0xC, 6, 0x0A)], parsed
        dut._log.info(f"PASS test_census_midi: {parsed} at 31,250 baud exactly")
    finally:
        h.close()
