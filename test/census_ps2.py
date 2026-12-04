"""Census: PS/2 device (`ps2_device.pasm`) against an independent PS/2 host model."""
from __future__ import annotations

from typing import List, Optional

import cocotb

from census_common import US, boot, push_schedule, run


def odd_parity(b: int) -> int:
    return 1 - bin(b).count("1") % 2


class PS2Host:
    """Independent PS/2 host (A. Chapweske, "The PS/2 Mouse/Keyboard Protocol"; IBM PS/2
    technical reference), open collector with pull-ups on CLK and DATA.

    Device to host: reads DATA on each falling CLK edge: start 0, 8 data LSB first, odd parity,
    stop 1. Host to device (`send`): pulls CLK low for 110 us (>= 100 us), pulls DATA low, then
    releases CLK; 5 us after each falling edge it puts the next bit on DATA (8 data, parity,
    stop = released) and checks the device ACKs (DATA low) at the 11th falling edge and releases
    the bus after it. Checks the device's clock: low and high 30..50 us; while the device sends,
    DATA changes >= 5 us from either clock edge; the first clock comes within 15 ms of the
    request to send."""

    def __init__(self):
        self.t = 0
        self.clk_low = False
        self.data_low = False
        self.prev_clk = 1
        self.prev_data = 1
        self.bits: List[int] = []
        self.received: List[dict] = []
        self.sent: List[dict] = []
        self.clk_edges: List[int] = []
        self.data_edges: List[int] = []
        self.tx: Optional[dict] = None  # host-to-device in progress
        self.rts_times: List[int] = []  # the host's own CLK release

    def send(self, byte: int) -> None:
        self.tx = {"byte": byte, "t0": self.t, "phase": "inhibit", "k": 0, "set_at": None,
                   "bits": [(byte >> i) & 1 for i in range(8)] + [odd_parity(byte), 1]}
        self.clk_low = True

    def step(self, dev_clk_low: bool, dev_data_low: bool):
        t = self.t
        tx = self.tx
        if tx is not None:
            if tx["phase"] == "inhibit" and t == tx["t0"] + 110 * US:
                self.data_low = True
            if tx["phase"] == "inhibit" and t == tx["t0"] + 115 * US:
                self.clk_low = False
                tx["phase"], tx["rts"] = "clocked", t
                self.rts_times.append(t)
            if tx["set_at"] == t:
                k = tx["k"] - 1
                self.data_low = not tx["bits"][k]
        clk = 0 if (dev_clk_low or self.clk_low) else 1
        data = 0 if (dev_data_low or self.data_low) else 1
        if clk != self.prev_clk:
            self.clk_edges.append(t)
            if clk == 0:  # falling edge
                if tx is not None and tx["phase"] == "clocked":
                    if tx["k"] == 0:
                        tx["first_clock_ms"] = (t - tx["rts"]) / US / 1000
                    tx["k"] += 1
                    if tx["k"] <= 10:
                        tx["set_at"] = t + 5 * US
                    else:  # 11th falling edge: the device's ACK
                        tx["ack"] = data == 0
                        tx["phase"] = "ack"
                elif tx is None:
                    self.bits.append(data)
                    if len(self.bits) == 11:
                        b = self.bits
                        v = sum(x << i for i, x in enumerate(b[1:9]))
                        self.received.append({"value": v, "start": b[0], "parity_ok": b[9] == odd_parity(v),
                                              "stop": b[10], "t": t})
                        self.bits = []
            elif tx is not None and tx["phase"] == "ack":  # rising edge after the ACK clock
                tx["phase"] = "done"
        if tx is not None and tx["phase"] == "done" and data == 1:
            self.sent.append(tx)
            self.tx = None
        if data != self.prev_data and tx is None and self.bits:
            self.data_edges.append(t)
        self.prev_clk, self.prev_data = clk, data
        self.t += 1
        return clk, data

    def clock_times_us(self) -> List[float]:
        e = self.clk_edges
        return [(b - a) / US for a, b in zip(e, e[1:]) if (b - a) < 60 * US and a not in self.rts_times]


@cocotb.test()
async def test_census_ps2(dut):
    """A keyboard session: the device sends 0xAA (self-test passed); the host sends 0xED (set
    LEDs), the device reads it (HOST_TX) and answers 0xFA; the host sends 0x02 (Num Lock), the
    device reads it and answers 0xFA. Checks every frame's start, parity and stop bits, the ACKs,
    the 12.5 kHz device clock (low/high 30..50 us), DATA set-up/hold >= 5 us, and that the pads
    only ever pull low."""
    h = await boot(dut, {2: "ps2_device"}, host={2: [0xAA]}, stream=True)
    try:
        host = PS2Host()

        def peer(t, uo, uio_out, uio_oe):
            assert (uio_out & 0x3) == 0, "PS/2 pad driven high"
            clk, data = host.step(bool(uio_oe & 1), bool(uio_oe & 2))
            return 0, 0xFC | (data << 1) | clk

        await run(h, 50_000, peer=peer, uio_in=0xFF)
        host.send(0xED)
        await run(h, 60_000, peer=peer, uio_in=0xFF)
        assert host.tx is None, "host-to-device 0xED did not complete"
        got1 = await h.read_host_tx(2)
        await run(h, 50_000, peer=peer, pushes=push_schedule(2, [0xFA], 100, 64), uio_in=0xFF)
        host.send(0x02)
        await run(h, 60_000, peer=peer, uio_in=0xFF)
        got2 = await h.read_host_tx(2)
        await run(h, 50_000, peer=peer, pushes=push_schedule(2, [0xFA], 100, 64), uio_in=0xFF)

        rx = host.received
        assert [r["value"] for r in rx] == [0xAA, 0xFA, 0xFA], f"host received {[hex(r['value']) for r in rx]}"
        assert all(r["start"] == 0 and r["stop"] == 1 and r["parity_ok"] for r in rx), f"frames {rx}"
        assert (got1, got2) == (0xED, 0x02), f"device read {got1:#x}, {got2:#x}"
        assert [s["ack"] for s in host.sent] == [True, True], "device did not ACK"
        first = [s["first_clock_ms"] for s in host.sent]
        assert all(f <= 15 for f in first), f"first clock {first} ms after request to send"
        half = host.clock_times_us()
        assert all(30 <= x <= 50 for x in half), f"clock half periods {sorted(set(half))} us"
        # device-to-host DATA changes: >= 5 us from every clock edge
        ce = host.clk_edges
        for e in host.data_edges:
            near = min(abs(e - c) for c in ce)
            assert near >= 5 * US, f"DATA change {near / US} us from a clock edge"
        dut._log.info(
            f"PASS test_census_ps2: device->host {[hex(r['value']) for r in rx]}, host->device "
            f"{got1:#x} {got2:#x} ACKed, clock half periods {sorted(set(half))} us, first clock {first} ms"
        )
    finally:
        h.close()
