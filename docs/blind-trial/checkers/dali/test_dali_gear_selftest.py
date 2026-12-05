"""Self-test of the DALI gear model against the pure-Python reference control device.

Run:  python3 -m pytest -q docs/blind-trial/checkers/dali/test_dali_gear_selftest.py
  or: python3 docs/blind-trial/checkers/dali/test_dali_gear_selftest.py

Positive cases: random 16/24-bit forward frames at half-bit x0.9..x1.1 with jitter, and every
answer kind at settling times across 5.5..10.5 ms and gear half-bits x0.9..x1.1. The gear must
decode every frame exactly and report no violation; the reference must decode every valid
backward frame exactly, see no answer when there is none, and reject every corrupted one.

Negative cases: each rule the gear checks is broken once on purpose; the gear must report it,
at the cycle where it happens.
"""
from __future__ import annotations

import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from dali_gear import (  # noqa: E402
    AnswerPlan, DaliGear, decode_forward, TE_US, TX_HALF_MIN_US, TX_HALF_MAX_US,
    TX_DOUBLE_MIN_US, TX_DOUBLE_MAX_US, SETTLE_FB_MIN_US, SETTLE_FB_MAX_US,
)
from dali_ref import RefControlDevice, RefTx, run_bus  # noqa: E402

CLK = 1e6           # 1 us ticks: fast, still 400+ ticks per half bit
KINDS = ["none", "valid", "corrupt_spec", "corrupt_short", "corrupt_long", "corrupt_timing"]


def run(txs, plans=(), clk=CLK, collide=None):
    gear = DaliGear(clk_hz=clk)
    for p in plans:
        gear.queue(p)
    ref = RefControlDevice(txs, clk_hz=clk)
    if collide:
        ref.collide_at = collide
    run_bus(gear, ref, max_cycles=int(clk * 0.2 * (len(txs) + 1)))
    return gear, ref


def rand_frame(rng):
    n = rng.choice([2, 3])
    return bytes(rng.randrange(256) for _ in range(n))


def test_decode_forward_known_frames():
    d = decode_forward(bytes([0xFF, 0x90]))
    assert d["address"] == "broadcast" and d["name"] == "QUERY STATUS" and d["answer_expected"]
    d = decode_forward(bytes([0x01, 0x05]))
    assert d["address"] == "short 0" and d["name"] == "RECALL MAX LEVEL"
    d = decode_forward(bytes([0xFE, 0x80]))
    assert d["address"] == "broadcast" and d["kind"] == "DAPC" and d["level"] == 0x80
    d = decode_forward(bytes([0x83, 0x20]))
    assert d["address"] == "group 1" and d["name"] == "RESET" and d["send_twice"]
    d = decode_forward(bytes([0xA3, 0x55]))
    assert d["kind"] == "special" and d["name"] == "DTR0" and d["operand"] == 0x55
    d = decode_forward(bytes([0xFD, 0x00]))
    assert d["address"] == "broadcast unaddressed"
    d = decode_forward(bytes([0x7F, 0x99]))
    assert d["address"] == "short 63" and d["name"] == "QUERY DEVICE TYPE"
    d = decode_forward(bytes([0xFF, 0xFE, 0x30]))
    assert d["address"] == "device broadcast" and d["instance"] == "device" and d["opcode"] == 0x30
    d = decode_forward(bytes([0x05, 0x01, 0x10]))
    assert d["address"] == "device short 2" and d["instance"] == "number 1"


def test_random_positive():
    rng = random.Random(1)
    txs, plans = [], []
    for i in range(240):
        kind = KINDS[i % len(KINDS)]
        settle = [SETTLE_FB_MIN_US, SETTLE_FB_MAX_US, rng.uniform(SETTLE_FB_MIN_US, SETTLE_FB_MAX_US)][i % 3]
        gscale = [0.9, 1.1, rng.uniform(0.9, 1.1)][(i // 3) % 3]
        cscale = [0.9, 1.1, rng.uniform(0.9, 1.1)][(i // 9) % 3]
        txs.append(RefTx(rand_frame(rng), scale=cscale, jitter=0.015, seed=i, gap_us=rng.uniform(14200, 30000)))
        plans.append(AnswerPlan(kind=kind, data=rng.randrange(256), settle_us=settle,
                                scale=gscale, jitter=0.015, seed=1000 + i))
    gear, ref = run(txs, plans)
    assert gear.violations == [], "\n".join(map(str, gear.violations[:10]))
    assert len(gear.frames) == len(txs)
    for tx, f, p in zip(txs, gear.frames, plans):
        assert f.valid and f.data == tx.data, (tx.data.hex(), f.data.hex())
        assert f.start == tx.start
        if p.kind == "none":
            assert tx.answer == "none"
        elif p.kind == "valid":
            assert tx.answer == "valid" and tx.answer_byte == p.data, (tx.answer, tx.answer_byte, p)
            # backward frame timing, measured by the reference on the bus
            # from the end of the last forward bit as a receiver sees it: the last edge, plus
            # one nominal half bit when the last bit is a '1' (CHECKER_NOTES, ambiguity A2)
            ff_end = tx.edges[-1][0] + (TE_US * CLK / 1e6 if tx.data[-1] & 1 else 0)
            settle_us = (tx.bf_edges[0][0] - ff_end) * 1e6 / CLK
            assert SETTLE_FB_MIN_US - 2 <= settle_us <= SETTLE_FB_MAX_US + 2, settle_us
            for (c0, l0), (c1, _) in zip(tx.bf_edges, tx.bf_edges[1:]):
                d = (c1 - c0) * 1e6 / CLK
                assert (TX_HALF_MIN_US <= d <= TX_HALF_MAX_US) or (TX_DOUBLE_MIN_US <= d <= TX_DOUBLE_MAX_US), d
        else:
            assert tx.answer == "invalid", (p.kind, tx.answer, tx.answer_byte)
    print(f"random positive: {len(txs)} transactions, 0 violations")


def test_50mhz_nominal():
    """A few transactions at the chip's 50 MHz clock (cycle-accurate thresholds)."""
    rng = random.Random(7)
    txs = [RefTx(bytes([0xFF, 0x90]), gap_us=14000), RefTx(bytes([0x05, 0xFE, 0x30]), scale=1.1, gap_us=14000),
           RefTx(bytes([0x7F, 0x00]), scale=0.9, gap_us=14000)]
    plans = [AnswerPlan("valid", 0xA5, 5500, 0.9), AnswerPlan("valid", 0x3C, 10500, 1.1), AnswerPlan("none")]
    gear, ref = run(txs, plans, clk=50e6)
    assert gear.violations == [], gear.violations
    assert [f.data for f in gear.frames] == [t.data for t in txs]
    assert txs[0].answer_byte == 0xA5 and txs[1].answer_byte == 0x3C and txs[2].answer == "none"
    del rng


# ------------------------------------------------------------------------- negative cases
def _errs(gear, rule):
    return [v for v in gear.violations if v.rule == rule]


def test_half_bit_too_short_and_long():
    for scale in (0.85, 1.15):
        txs = [RefTx(bytes([0xFF, 0x90]), scale=scale)]
        gear, _ = run(txs, [AnswerPlan("none")])
        errs = _errs(gear, "bit-timing")
        assert errs, scale
        # first offending phase: start bit's low half, detected at the mid-bit edge
        assert errs[0].cycle == txs[0].edges[1][0], (errs[0], txs[0].edges[:3])


def test_one_half_bit_out_of_window():
    def mut(h, d):
        d = list(d)
        d[7] = int(round(CLK * 1e-6 * 480))     # one half bit of 480 us, max is 466.7
        return h, d
    txs = [RefTx(bytes([0x00, 0xFF]), mutate=mut)]   # data starts 0,0,...: half 7 is its own phase
    gear, _ = run(txs, [AnswerPlan("none")])
    errs = _errs(gear, "bit-timing")
    assert len(errs) >= 1
    # the phase ends at the 8th half-bit boundary
    assert any(abs(e.cycle - (txs[0].start + int(round(7 * TE_US)) + 480)) <= 2 for e in errs), errs


def test_missing_mid_bit_transition():
    def mut(h, d):
        h = list(h)
        h[4], h[5] = 0, 0        # bit 2 (data bit 1): low-low, no mid-bit edge
        return h, d
    txs = [RefTx(bytes([0x55, 0x55]), mutate=mut)]
    gear, _ = run(txs, [AnswerPlan("valid", 0x12)])
    assert gear.errors(), "manchester violation not reported"
    assert not gear.frames[0].valid and gear.frames[0].bf_start is None   # gear does not answer


def test_start_bit_zero():
    def mut(h, d):
        return [1, 0] + list(h[2:]), d
    txs = [RefTx(bytes([0xAA, 0x0F]), mutate=mut)]
    gear, _ = run(txs, [AnswerPlan("none")])
    assert gear.errors()


def test_frame_size():
    def mut(h, d):
        return list(h) + [0, 1], list(d) + [d[-1], d[-1]]   # 17 data bits
    txs = [RefTx(bytes([0xFF, 0x00]), mutate=mut)]
    gear, _ = run(txs, [AnswerPlan("none")])
    errs = _errs(gear, "frame-size")
    assert errs and "17 data bits" in errs[0].msg


def test_forward_forward_settling():
    txs = [RefTx(bytes([0xFF, 0x00]), listen=False), RefTx(bytes([0xFF, 0x05]), gap_us=10000)]
    gear, _ = run(txs, [AnswerPlan("none")] * 2)
    errs = _errs(gear, "settling-ff-ff")
    assert len(errs) == 1 and errs[0].cycle == txs[1].start


def test_stop_condition():
    txs = [RefTx(bytes([0xFF, 0x00]), listen=False), RefTx(bytes([0xFF, 0x05]), gap_us=2420)]
    gear, _ = run(txs, [AnswerPlan("none")] * 2)
    errs = _errs(gear, "stop-condition")
    assert len(errs) == 1 and errs[0].cycle == txs[1].start
    assert len(gear.frames) == 2 and all(f.valid for f in gear.frames)


def test_backward_forward_settling():
    # the reference does not wait for the answer: it starts its next frame 1 ms after the end
    # of the gear's backward frame (6 ms settling + 18 nominal half bits)
    txs = [RefTx(bytes([0xFF, 0x90]), listen=False),
           RefTx(bytes([0xFF, 0x05]), gap_us=6000 + 18 * TE_US + 1000)]
    gear, _ = run(txs, [AnswerPlan("valid", 0xFF, 6000), AnswerPlan("none")])
    assert abs(gear.to_us(txs[1].start - gear.frames[0].bf_end) - 1000) < 10   # 1 us ticks round each half bit
    errs = _errs(gear, "settling-bf-ff")
    assert len(errs) == 1 and errs[0].cycle == txs[1].start


def test_collision_during_backward_frame():
    txs = [RefTx(bytes([0xFF, 0x90]))]
    # the reference pulls the bus 8 ms after its frame, in the middle of the gear's answer
    gear = DaliGear(clk_hz=CLK)
    gear.queue(AnswerPlan("valid", 0x00, 6000))
    ref = RefControlDevice(txs, clk_hz=CLK)
    probe = RefControlDevice([RefTx(bytes([0xFF, 0x90]))], clk_hz=CLK)
    probe._build(probe.txs[0], ref.next_start)
    t_end = probe.txs[0].end
    ref.collide_at = (t_end + 8000, t_end + 8300)
    run_bus(gear, ref, max_cycles=int(CLK * 0.2))
    errs = _errs(gear, "collision")
    assert errs and errs[0].cycle == t_end + 8000, (errs, t_end)


def main():
    tests = [v for k, v in sorted(globals().items()) if k.startswith("test_")]
    for t in tests:
        t()
        print(f"PASS {t.__name__}")


if __name__ == "__main__":
    main()
