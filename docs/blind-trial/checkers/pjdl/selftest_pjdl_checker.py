"""Self-test of the PJDL far-end model against the pure-Python reference transmitter.

Run: python3 docs/blind-trial/checkers/pjdl/selftest_pjdl_checker.py

Positive cases must decode every frame, deliver every response and report no violation.
Each negative case breaks one rule of the spec in the transmitter and must be reported.
"""
from __future__ import annotations

import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from pjdl_far_end import (BIT, MEDIUM_FREE, PJON_ACK, PJON_NAK, BusMonitor, FrameExpectation,
                          PjdlFarEnd)
from pjdl_ref_tx import RefTx


def simulate(frames, exps, tx_kw=None, rx_kw=None, foreign=None, max_cycles=None):
    tx = RefTx(frames, **(tx_kw or {}))
    rx = PjdlFarEnd(**(rx_kw or {}))
    for e in exps:
        rx.expect(e)
    mon = BusMonitor()
    oe = out = far = 0
    limit = max_cycles or (60_000 + sum(30_000 * (len(f) + 6) for f in frames))
    quiet = 0
    for t in range(limit):
        others = far | (foreign(t) if foreign else 0)
        bus = mon.check(t, out, oe, others)
        oe, out = tx.step(t, bus)
        far = rx.step(t, bus)
        quiet = quiet + 1 if (tx.done and rx.idle and bus == 0) else 0
        if quiet > 3 * BIT:
            break
    return tx, rx, mon


def rand_frames(rng, count, max_len):
    return [[rng.randrange(256) for _ in range(rng.randint(1, max_len))] for _ in range(count)]


def exps_for(frames, rng, responses=None):
    out = []
    for i, f in enumerate(frames):
        r = responses[i] if responses else rng.choice([PJON_ACK, PJON_NAK, None, rng.randrange(1, 256)])
        out.append(FrameExpectation(len(f), f, r, after_pulses=rng.randint(0, 3),
                                    delay=rng.randint(5, 200)))
    return out


def positive(name, rng, tx_kw=None, rx_kw=None, foreign=None, frames=None, exps=None):
    frames = frames or rand_frames(rng, 5, 10)
    exps = exps or exps_for(frames, rng)
    tx, rx, mon = simulate(frames, exps, tx_kw, rx_kw, foreign)
    v = rx.violations + mon.violations
    got = [f["bytes"] for f in rx.frames]
    want_resp = [e.response for e in exps]
    ok = not v and got == frames and tx.responses == want_resp
    print(f"{'PASS' if ok else 'FAIL'} positive {name}: {len(frames)} frames, lengths "
          f"{[len(f) for f in frames]}, responses {[hex(r) if r is not None else None for r in tx.responses]}"
          + (f", notes {rx.notes}" if rx.notes else ""))
    if not ok:
        print("   violations:", v[:6])
        print("   decoded:", got, "expected:", frames)
        print("   tx got responses:", tx.responses, "expected:", want_resp)
    return ok


def negative(name, expect_substr, rng, tx_kw=None, rx_kw=None, foreign=None, frames=None,
             exps=None):
    frames = frames or rand_frames(rng, 2, 6)
    exps = exps or exps_for(frames, rng, [PJON_ACK, None])
    tx, rx, mon = simulate(frames, exps, tx_kw, rx_kw, foreign)
    v = rx.violations + mon.violations
    hit = [m for m in v if expect_substr in m[1]]
    ok = bool(hit)
    first = hit[0] if hit else (v[0] if v else None)
    print(f"{'PASS' if ok else 'FAIL'} negative {name}: "
          f"{'reported' if ok else 'NOT reported'} -> {first}")
    return ok


def main():
    rng = random.Random(0x9D1)
    res = []

    res.append(positive("nominal timing, random bytes/lengths/answers", rng))
    res.append(positive("all-zero and all-one bytes", rng,
                        frames=[[0x00, 0xFF, 0x00], [0xFF], [0x00], [0x80, 0x01, 0x7F, 0xFE]]))
    # the INTERFACE.md timing: 4 extra cycles on bit 7 of every byte but the last, 2 on the last
    fr = rand_frames(rng, 3, 8)
    st = {}
    for fi, f in enumerate(fr):
        for bi in range(len(f)):
            st[(fi, bi, 7)] = 4 if bi < len(f) - 1 else 2
    res.append(positive("INTERFACE.md timing (2204/2202-cycle last bits)", rng, frames=fr,
                        tx_kw={"stretch": st}))
    res.append(positive("slow bits (2280) and jittered pads 5300..5600", rng,
                        tx_kw={"bit": 2280, "pad_jitter": lambda: rng.randint(-200, 100)}))
    res.append(positive("fast bits (2170) and short pads (5300)", rng,
                        tx_kw={"bit": 2170, "pad_hi": 5300}))
    res.append(positive("long pads (6300)", rng, tx_kw={"pad_hi": 6300}))
    res.append(positive("extended preamble (1 ms first pad)", rng, tx_kw={"first_pad_hi": 50_000}))
    res.append(positive("keep-busy 400 cycles, 600-cycle gaps", rng,
                        tx_kw={"kb": 400, "kb_gap": 600}))

    def foreign_burst(t):  # another node's 11 us pulses every 5000 cycles, up to cycle 40000
        return 1 if (t < 40_000 and t % 5000 < 550) else 0
    res.append(positive("carrier sense honoured after foreign activity", rng,
                        rx_kw={"tolerate_glitches": True}, foreign=foreign_burst))

    fr = rand_frames(rng, 3, 5)
    res.append(positive("no response requested (no keep-busy)", rng, tx_kw={"listen": False},
                        frames=fr, exps=[FrameExpectation(len(f), f, None, sender_listens=False)
                                         for f in fr]))
    res.append(negative("keep-busy pulses when no response was requested", "while idle", rng,
                        frames=[[0x33]], exps=[FrameExpectation(1, [0x33], None,
                                                                sender_listens=False)]))
    res.append(negative("sync pad too short (5000)", "sync pad", rng, tx_kw={"pad_hi": 5000}))
    res.append(negative("sync pad too long (6500)", "sync pad", rng, tx_kw={"pad_hi": 6500}))
    res.append(negative("data bits too long (2400, drift)", "bit", rng, tx_kw={"bit": 2400}))
    res.append(negative("data bits too short (1900)", "bit", rng, tx_kw={"bit": 1900}))
    res.append(negative("pad low bit too long (3300)", "pad low bit", rng, tx_kw={"pad_lo": 3300}))
    res.append(negative("MSB first", "decoded bytes", rng, tx_kw={"msb_first": True},
                        frames=[[0x01, 0x35], [0xC4]]))
    res.append(negative("only 2 initializer pads", "", rng, tx_kw={"init_pads": 2}))
    res.append(negative("bit stretched by 3000 (FIFO underrun)", "byte", rng,
                        tx_kw={"stretch": {(0, 1, 7): 3000}}, frames=[[0x12, 0x34, 0x56], [0x9]]))
    res.append(negative("bit 3 stretched by 1000", "bit grid", rng,
                        tx_kw={"stretch": {(0, 0, 3): 1000}}, frames=[[0x0F], [0x9]]))
    res.append(negative("medium free too short (10000)", "medium was free", rng,
                        tx_kw={"carrier": 10_000}, rx_kw={"tolerate_glitches": True},
                        foreign=foreign_burst))
    res.append(negative("foreign pulse not tolerated while idle", "while idle", rng,
                        foreign=foreign_burst))
    res.append(negative("keep-busy pulse too long (1200)", "keep-busy", rng, tx_kw={"kb": 1200}))
    res.append(negative("keep-busy pulse too short (200)", "keep-busy", rng, tx_kw={"kb": 200}))
    res.append(negative("keep-busy gaps too long (2000)", "stopped keeping", rng,
                        tx_kw={"kb_gap": 2000}))
    res.append(negative("no keep-busy at all", "stopped keeping", rng, tx_kw={"listen": False}))
    res.append(negative("gives up before the timeout", "stopped keeping", rng,
                        tx_kw={"listen_extra": -1200}, frames=[[0x55, 0xAA]], exps=[
                            FrameExpectation(2, [0x55, 0xAA], None)]))
    res.append(negative("transmitter drives during the response", "contention", rng,
                        tx_kw={"drive_in_response": True}, frames=[[0x42]],
                        exps=[FrameExpectation(1, [0x42], PJON_ACK, 1, 40)]))
    res.append(negative("answer after the sender gave up", "gave up", rng, frames=[[0x42]],
                        exps=[FrameExpectation(1, [0x42], PJON_ACK, 8, 40)]))
    res.append(negative("frame shorter than expected", "frame ended after", rng, frames=[[1, 2]],
                        exps=[FrameExpectation(3, None, None)]))
    res.append(negative("frame longer than expected", "", rng, frames=[[1, 2, 3]],
                        exps=[FrameExpectation(2, None, None)]))

    n_ok = sum(res)
    print(f"\n{n_ok}/{len(res)} self-test cases pass (MEDIUM_FREE = {MEDIUM_FREE} cycles)")
    return 0 if n_ok == len(res) else 1


if __name__ == "__main__":
    sys.exit(main())
