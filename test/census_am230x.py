"""Census: AM2302 / DHT22 host (`am230x_host.pasm`) against an independent sensor model."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import US, boot, push_schedule, run
from rp2350_loader import encode_spi_word_cycles, make_readback_lane_cmd


def am2302_bytes(rh10: int, t10: int) -> List[int]:
    """Humidity and temperature in tenths (temperature sign in bit 15), then the checksum."""
    t = (0x8000 | -t10) if t10 < 0 else t10
    b = [rh10 >> 8, rh10 & 0xFF, t >> 8, t & 0xFF]
    return b + [sum(b) & 0xFF]


class AM2302:
    """Independent AM2302 sensor (Aosong AM2302 datasheet): when the host releases SDA after
    holding it low 0.8..20 ms, the sensor waits 30 us, pulls low 80 us, releases 80 us, then
    sends 40 bits MSB first, each 50 us low then 26 us (0) or 70 us (1) released, and ends with
    50 us low. It checks the host's start time and that the host never pulls SDA low while the
    sensor is answering."""

    def __init__(self):
        self.t = 0
        self.prev = 1
        self.fall = 0
        self.data: List[int] = []
        self.plan: List[tuple] = []  # (start, end) of the sensor's low pulses
        self.answer_end = -1
        self.starts_ms: List[float] = []
        self.bit_starts: List[int] = []

    def answer(self, data: List[int]) -> None:
        self.data = data

    def sensor_low(self, t: int) -> bool:
        return any(a <= t < b for a, b in self.plan)

    def step(self, host_low: bool) -> int:
        t = self.t
        if t < self.answer_end:
            assert not host_low, f"host pulled SDA low during the answer at {t}"
        bus = 0 if (host_low or self.sensor_low(t)) else 1
        if self.prev == 1 and bus == 0 and host_low and t >= self.answer_end:
            self.fall = t
        if self.prev == 0 and bus == 1 and t >= self.answer_end and self.data:
            low = (t - self.fall) / US / 1000
            if 0.8 <= low:
                self.starts_ms.append(low)
                s = t + 30 * US
                self.plan = [(s, s + 80 * US)]
                s += 160 * US
                bits = [(b >> (7 - k)) & 1 for b in self.data for k in range(8)]
                self.bit_starts = []
                for bit in bits:
                    self.bit_starts.append(s)
                    self.plan.append((s, s + 50 * US))
                    s += 50 * US + (70 if bit else 26) * US
                self.plan.append((s, s + 50 * US))
                self.answer_end = s + 50 * US
                self.data = []
        self.prev = bus
        self.t += 1
        return bus


@cocotb.test()
async def test_census_am230x(dut):
    """Two measurements. The first (65.2 %RH, -10.1 C) runs uninterrupted, for sigrok; the host
    reads back the last byte, the checksum. In the second (35.0 %RH, 23.4 C) the host reads every
    byte back 30 us into the 50 us low pulse after it, as a real host would: the read pauses the lanes
    for 65 cycles while the sensor keeps going. Checks the start signal is 0.8..20 ms and every
    byte the program publishes."""
    m1, m2 = am2302_bytes(652, -101), am2302_bytes(350, 234)
    h = await boot(dut, {2: "am230x_host"}, stream=True)
    try:
        s = AM2302()
        bus = {"v": 1}

        def peer(t, uo, uio_out, uio_oe):
            assert (uio_out & 1) == 0, "SDA driven high"
            bus["v"] = s.step(bool(uio_oe & 1))
            return 0, 0xFE | bus["v"]

        s.answer(m1)
        await run(h, 52_000 + 10_000 + 40 * 6_000 + 10_000, peer=peer, pushes=push_schedule(2, [1], 10, 64), uio_in=1)
        assert s.answer_end < s.t, "measurement 1 not finished"
        last1 = await h.read_host_tx(2)
        assert last1 == m1[4], f"published checksum {last1:#x}, expected {m1[4]:#x}"

        # measurement 2, with a live readback of each byte
        s.answer(m2)
        got: List[int] = []
        await run(h, 52_000 + 5_000, peer=peer, pushes=push_schedule(2, [2], 10, 64), uio_in=bus["v"])
        reads = [s.bit_starts[8 * k] + 30 * US for k in range(1, 5)] + [s.answer_end + 10 * US]
        for at in reads:
            n = at - s.t
            assert n > 0
            await run(h, n, peer=peer, uio_in=bus["v"])
            # readback: the lanes pause; the sensor (and the bus) keep going
            for ui in encode_spi_word_cycles(make_readback_lane_cmd(2)) + [0x80]:
                uo, _, oe = await h.step(1, ui, 0xFE | bus["v"])
                bus["v"] = s.step(bool(oe & 1))
            got.append(uo)
        assert got == m2, f"host read {[hex(x) for x in got]}, sensor sent {[hex(x) for x in m2]}"
        assert all(0.8 <= x <= 20 for x in s.starts_ms), f"start signals {s.starts_ms} ms"
        dut._log.info(f"PASS test_census_am230x: bytes {[hex(x) for x in got]}, start {s.starts_ms} ms")
    finally:
        h.close()
