"""Census: TI SDQ master (`sdq_master.pasm`) against an independent bq2023-like device."""
from __future__ import annotations

from typing import List

import cocotb

from census_common import US, boot, run
from rp2350_loader import make_host_rx_cmd


def crc8_maxim(data: List[int]) -> int:
    crc = 0
    for b in data:
        for _ in range(8):
            mix = (crc ^ b) & 1
            crc >>= 1
            if mix:
                crc ^= 0x8C
            b >>= 1
    return crc


class SdqDevice:
    """Independent SDQ slave with the bq2023 datasheet timing (standard speed, 1-Wire
    compatible). A low of >= 480 us is a reset: 30 us after SDQ rises the device pulls it low
    for 120 us (presence). Then each falling edge starts a slot: written bits are sampled 30 us
    after the edge; when the device sends, a 0 holds SDQ low until 16 us after the edge. It
    answers Skip ROM (0xCC) then Read Memory (0xF0, address low, address high) with the
    CRC-8 of the command and address, then memory bytes from that address. Records the slot,
    low and recovery times."""

    def __init__(self, memory: List[int]):
        self.mem = memory
        self.t = 0
        self.prev = 1
        self.fall = 0
        self.rise = 0
        self.pull_from = self.pull_until = -1
        self.sample_at = -1
        self.state = "idle"
        self.reading = False
        self.bits: List[int] = []
        self.written: List[int] = []
        self.out: List[int] = []  # bits to send
        self.resets: List[float] = []
        self.slot_starts: List[int] = []
        self.lows: List[tuple] = []  # (kind, us)
        self.recovery: List[float] = []

    def _byte_written(self, b: int) -> None:
        self.written.append(b)
        if len(self.written) == 4 and self.written[:2] == [0xCC, 0xF0]:
            addr = self.written[2] | (self.written[3] << 8)
            data = [crc8_maxim(self.written[1:4])] + self.mem[addr:addr + 8]
            self.out = [(x >> k) & 1 for x in data for k in range(8)]

    def step(self, master_low: bool) -> int:
        t = self.t
        pull = self.pull_from <= t < self.pull_until
        bus = 0 if (master_low or pull) else 1
        if self.prev == 1 and bus == 0:
            self.fall = t
        if self.prev == 1 and bus == 0 and not pull:
            if self.state == "ready":
                if self.slot_starts:
                    self.recovery.append((t - self.rise) / US)
                self.slot_starts.append(t)
                if self.out:
                    bit = self.out.pop(0)
                    if not bit:
                        self.pull_from, self.pull_until = t + 1, t + 16 * US
                    self.reading = True
                else:
                    self.sample_at = t + 30 * US
                    self.reading = False
        if self.prev == 0 and bus == 1:
            low = (t - self.fall) / US
            if low >= 480:
                self.resets.append(low)
                self.pull_from, self.pull_until = t + 30 * US, t + 150 * US
                self.state, self.written, self.bits, self.out = "ready", [], [], []
                self.slot_starts = []
            elif self.state == "ready" and self.slot_starts and self.fall == self.slot_starts[-1]:
                self.lows.append(("read" if self.reading else "write", low, self.bits[-1] if self.bits and not self.reading else None))
            self.rise = t
        if t == self.sample_at:
            self.bits.append(bus)
            if len(self.bits) == 8:
                self._byte_written(sum(b << k for k, b in enumerate(self.bits)))
                self.bits = []
        self.prev = bus
        self.t += 1
        return bus


@cocotb.test()
async def test_census_sdq(dut):
    """Reset and presence; write Skip ROM (0xCC), Read Memory (0xF0) and address 0x0010; read
    the CRC-8 of command and address, then two memory bytes. Each result is read back while the
    master waits for its next operation. Checks the device saw every byte, the master read the
    CRC and data, and the bq2023 timing: reset low >= 480 us, slots 60..120 us, write-1 and read
    lows 1..15 us, write-0 low 60..120 us, recovery >= 1 us."""
    mem = [(0x30 + i * 7) & 0xFF for i in range(32)]
    h = await boot(dut, {2: "sdq_master"})
    try:
        dev = SdqDevice(mem)

        def peer(t, uo, uio_out, uio_oe):
            assert (uio_out & 1) == 0, "SDQ pad driven high"
            return 0, 0xFE | dev.step(bool(uio_oe & 1))

        results = []
        ops = [[0x00], [0x01, 0xCC], [0x01, 0xF0], [0x01, 0x10], [0x01, 0x00], [0x02], [0x02], [0x02]]
        for op in ops:
            for b in op:
                await h.send_cmd(make_host_rx_cmd(2, b))
            await run(h, 50_000 if op == [0x00] else 28_500, peer=peer, uio_in=0xFF)
            results.append(await h.read_host_tx(2))
        crc = crc8_maxim([0xF0, 0x10, 0x00])
        assert results[0] >> 7 == 0, f"no presence: HOST_TX {results[0]:#x}"
        assert results[1:5] == [0xCC, 0xF0, 0x10, 0x00], f"write echoes {[hex(x) for x in results[1:5]]}"
        assert results[5:] == [crc, mem[0x10], mem[0x11]], f"read {[hex(x) for x in results[5:]]}, expected {[hex(crc), hex(mem[0x10]), hex(mem[0x11])]}"
        assert dev.written == [0xCC, 0xF0, 0x10, 0x00], f"device got {[hex(x) for x in dev.written]}"
        assert len(dev.resets) == 1 and dev.resets[0] >= 480, f"reset low {dev.resets} us"
        slots = [(b - a) / US for a, b in zip(dev.slot_starts, dev.slot_starts[1:]) if b - a < 200 * US]
        assert slots and all(60 <= s <= 120 for s in slots), f"slots {sorted(set(slots))} us"
        for kind, low, _ in dev.lows:
            if kind == "write":
                assert 1 <= low <= 15 or 60 <= low <= 120, f"write low {low} us"
            else:
                assert 1 <= low <= 16.1, f"read low {low} us"
        assert all(r >= 1 for r in dev.recovery), f"recovery {min(dev.recovery)} us"
        dut._log.info(
            f"PASS test_census_sdq: presence, wrote CC F0 10 00, read CRC {crc:#x} data "
            f"{mem[0x10]:#x} {mem[0x11]:#x}; slots {sorted(set(slots))} us, lows {sorted(set(l for _, l, _ in dev.lows))} us"
        )
    finally:
        h.close()
