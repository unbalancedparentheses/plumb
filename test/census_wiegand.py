"""Census: Wiegand 26-bit transmitter (`wiegand_tx.pasm`) against an independent controller."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import US, boot, push_schedule, run


def h10301(facility: int, card: int) -> List[int]:
    """HID H10301 26-bit format: even parity over the next 12 bits, 8-bit facility code, 16-bit
    card number, odd parity over the 12 bits before it."""
    body = [(facility >> k) & 1 for k in range(7, -1, -1)] + [(card >> k) & 1 for k in range(15, -1, -1)]
    return [sum(body[:12]) % 2] + body + [1 - sum(body[12:]) % 2]


class WiegandController:
    """Independent Wiegand controller input (SIA AC-01): DATA0 and DATA1 pulled up; a low pulse
    on DATA0 is a 0, on DATA1 a 1. Checks the pulse width (20..100 us), the interval between
    pulses (200 us..20 ms), that the lines are never low together, and the H10301 parity."""

    def __init__(self):
        self.bits: List[int] = []
        self.widths: List[float] = []
        self.starts: List[int] = []
        self.prev = (1, 1)
        self.fall = 0

    def step(self, t: int, d0: int, d1: int) -> None:
        assert (d0, d1) != (0, 0), f"DATA0 and DATA1 low together at cycle {t}"
        p0, p1 = self.prev
        for line, (old, new) in enumerate(((p0, d0), (p1, d1))):
            if old == 1 and new == 0:
                self.fall = t
                self.starts.append(t)
                self.bits.append(line)
            elif old == 0 and new == 1:
                self.widths.append((t - self.fall) / US)
        self.prev = (d0, d1)


@cocotb.test()
async def test_census_wiegand(dut):
    """One H10301 frame, facility 123, card 4567: the controller must read 26 bits with both
    parities right, pulses of 20..100 us and intervals of 200 us..20 ms, and the pads must only
    ever pull low (open collector)."""
    bits = h10301(123, 4567)
    padded = bits + [0] * 6
    host = [26] + [sum(padded[i + k] << (7 - k) for k in range(8)) for i in range(0, 32, 8)]
    h = await boot(dut, {2: "wiegand_tx"}, host={2: host[:4]}, stream=True)
    try:
        ctl = WiegandController()
        state = {"uio": 0xFF}

        def peer(t, uo, uio_out, uio_oe):
            assert (uio_out & 0x3) == 0, "Wiegand pad driven high"
            d0 = 0 if uio_oe & 1 else 1
            d1 = 0 if uio_oe & 2 else 1
            ctl.step(t, d0, d1)
            return 0, 0xFC | (d1 << 1) | d0

        await run(h, 26 * 25000 + 80000, peer=peer, pushes=push_schedule(2, host[4:], 1000, 100),
                  uio_in=state["uio"])
        assert ctl.bits == bits, f"controller read {ctl.bits}, sent {bits}"
        b = ctl.bits
        assert sum(b[:13]) % 2 == 0 and sum(b[13:]) % 2 == 1, "H10301 parity"
        fc = sum(x << (7 - k) for k, x in enumerate(b[1:9]))
        card = sum(x << (15 - k) for k, x in enumerate(b[9:25]))
        assert (fc, card) == (123, 4567)
        assert all(20 <= w <= 100 for w in ctl.widths), f"pulse widths {set(ctl.widths)} us"
        iv = {(y - x) / US for x, y in zip(ctl.starts, ctl.starts[1:])}
        assert all(200 <= i <= 20000 for i in iv), f"intervals {iv} us"
        dut._log.info(f"PASS test_census_wiegand: FC {fc} card {card}, pulses {set(ctl.widths)} us, intervals {iv} us")
    finally:
        h.close()
