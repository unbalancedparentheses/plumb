"""Self-test of the receiver model (ir_model.Receiver) against the pure-Python reference transmitter.

Run: python3 -I docs/blind-trial/checkers/ir_irmp/selftest_ir_model.py   (or pytest on this file)

Positive cases: random frames of every protocol, repeats at the nominal period, carrier duty 1/4 and
1/3, timing 3 % slow and fast, carrier 3 % off. All must decode exactly with no violation.
Negative cases: each injects one fault and must produce at least one violation (and the expected
message), or decode differently.
"""
from __future__ import annotations

import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import ir_model as M  # noqa: E402


def run(schedule, end_us, **kw):
    ch, end = M.reference_transmit(schedule, end_us, **kw)
    return M.Receiver().decode(ch, end)


def rand_frames(rng):
    a, c = rng.randrange(256), rng.randrange(256)
    a16 = rng.randrange(1 << 16)
    sc, sd = rng.randrange(256), rng.randrange(256)
    return [
        ("NEC", [M.nec(a, a ^ 0xFF, c, c ^ 0xFF), M.nec_repeat(), M.nec_repeat()]),
        ("NECX", [M.nec(a16 & 0xFF, a16 >> 8, c, c ^ 0xFF)]),
        ("SAMSUNG32", [M.samsung32(sc, sc, sd, sd ^ 0xFF)] * 2),
        ("SIRC12", [M.sirc(12, rng.randrange(128), rng.randrange(32))] * 3),
        ("SIRC15", [M.sirc(15, rng.randrange(128), rng.randrange(256))] * 2),
        ("SIRC20", [M.sirc(20, rng.randrange(128), rng.randrange(32), rng.randrange(256))] * 2),
        ("RC5", [M.rc5(rng.randrange(2), rng.randrange(32), rng.randrange(64))] * 2),
        ("RC5X", [M.rc5(rng.randrange(2), rng.randrange(32), 64 + rng.randrange(64))] * 2),
    ]


def schedule_for(frames, t0=1000.0):
    """Frames at the nominal repeat period (a new key 150 ms later)."""
    sched, t = [], t0
    for i, f in enumerate(frames):
        if i:
            same = f == frames[i - 1] or f.proto == "NEC_REPEAT"
            t += M.period_us(f.proto) if same else 150_000.0
        sched.append((t, f))
    return sched, t + 120_000.0


def test_positive():
    rng = random.Random(1)
    n = 0
    for trial in range(12):
        for name, frames in rand_frames(rng):
            for kw in ({}, {"duty": 0.25}, {"time_scale": 1.03}, {"time_scale": 0.97},
                       {"carrier_scale": 1.03}, {"carrier_scale": 0.97, "duty": 0.45}):
                sched, end = schedule_for(frames)
                rep = run(sched, end, **kw)
                assert not rep.violations, f"{name} {kw}: unexpected violations\n{rep.summary()}"
                assert rep.decoded() == frames, f"{name} {kw}: decoded {list(map(str, rep.decoded()))}"
                # frame starts recovered to the cycle (RC-5: S1 start = first mark - 889 us)
                for d, (t, _) in zip(rep.frames, sched) if "time_scale" not in kw else ():
                    assert abs(d.start - M.cyc(t)) <= 1, (name, d.start, t)
                n += 1
    return n


def expect_fail(name, schedule, end_us, needle, **kw):
    rep = run(schedule, end_us, **kw)
    msgs = [m for _, m in rep.violations]
    assert any(needle in m for m in msgs), f"negative '{name}': no violation containing '{needle}'; got {msgs[:5]}"
    return rep


def test_negative():
    T = 1000.0
    E = 150_000.0
    ok = M.nec(0x00, 0xFF, 0x16, 0xE9)
    cases = 0

    # 1. one data bit corrupted on the wire (command inverse no longer matches)
    expect_fail("nec bit flip", [(T, M.nec(0x00, 0xFF, 0x16, 0xE8))], E, "inverse")
    cases += 1
    # 2. Samsung32 data inverse wrong
    expect_fail("samsung inverse", [(T, M.samsung32(7, 7, 2, 2))], E, "inverse")
    cases += 1
    # 3. leader 8 ms instead of 9 ms
    sym = M.frame_symbols(ok)
    sym[0] = (1, 8000.0)
    expect_fail("short leader", [(T, "NEC", sym)], E, "unknown leader")
    cases += 1
    # 4. NEC leader space 3.5 ms
    sym = M.frame_symbols(ok)
    sym[1] = (0, 3500.0)
    expect_fail("leader space", [(T, "NEC", sym)], E, "leader space")
    cases += 1
    # 5. all timing 8 % slow
    expect_fail("slow", [(T, ok)], E, "unknown leader", time_scale=1.08)
    expect_fail("sirc fast", [(T, M.sirc(12, 0x15, 1))], E, "unknown leader", time_scale=0.92)
    cases += 1
    cases += 1
    # 6. one NEC "1" space at 1.4 ms
    sym = M.frame_symbols(ok)
    i = next(k for k, (lv, d) in enumerate(sym) if not lv and d == M.NEC_ONE_SPACE)
    sym[i] = (0, 1400.0)
    expect_fail("bad 1 space", [(T, "NEC", sym)], E, "space 1400.0")
    cases += 1
    # 7. NEC frame with 31 bits (one bit dropped)
    sym = M.frame_symbols(ok)
    sym = sym[:2] + sym[4:]
    expect_fail("31 bits", [(T, "NEC", sym)], E, "31 data bits")
    cases += 1
    # 8. missing stop burst (last space then nothing): 32 bits, no stop
    sym = M.frame_symbols(ok)[:-2] + [(1, M.NEC_UNIT)]   # bit 31 without its space: becomes stop
    expect_fail("no stop", [(T, "NEC", sym)], E, "data bits")
    cases += 1
    # 9. NEC repeat too early (90 ms)
    expect_fail("repeat period", [(T, ok), (T + 90_000.0, M.nec_repeat())], E + 90_000.0, "start to start")
    cases += 1
    # 10. repeat code without a preceding frame of NEC
    expect_fail("orphan repeat", [(T, M.sirc(12, 1, 1)), (T + 60_000.0, M.nec_repeat())], E + 60_000.0, "nothing to repeat")
    cases += 1
    # 11. SIRC repeated after 60 ms instead of 45
    f = M.sirc(12, 0x15, 0x01)
    expect_fail("sirc period", [(T, f), (T + 60_000.0, f)], E + 60_000.0, "start to start")
    cases += 1
    # 12. SIRC with 13 bits
    sym = M.frame_symbols(M.sirc(12, 0x15, 0x01)) + [(0, 600.0), (1, 600.0)]
    expect_fail("sirc 13 bits", [(T, "SIRC", sym)], E, "13 bits")
    cases += 1
    # 13. SIRC 0.6 ms space stretched to 0.8 ms
    sym = M.frame_symbols(M.sirc(12, 0x15, 0x01))
    sym[3] = (0, 800.0)
    expect_fail("sirc space", [(T, "SIRC", sym)], E, "SIRC bit 1: space")
    cases += 1
    # 14. RC-5 with a 3-half-bit mark (no mid-bit transition)
    sym = M.frame_symbols(M.rc5(0, 5, 0x35))
    k = [i for i, (lv, d) in enumerate(sym) if lv and abs(d - M.RC5_HALF) < 1][-1]
    sym[k] = (1, 3 * M.RC5_HALF)
    expect_fail("rc5 manchester", [(T, "RC5", sym)], E, "expected 889 or 1778")
    cases += 1
    # 15. RC-5 decoded from a frame with one bit flipped differs from the original
    a = run([(T, M.rc5(0, 5, 0x35))], E).decoded()
    b = run([(T, M.rc5(0, 5, 0x34))], E).decoded()
    assert a == [M.rc5(0, 5, 0x35)] and b != a
    cases += 1
    # 16. RC-5 sent on a 38 kHz carrier instead of 36 kHz (+5.6 %)
    expect_fail("rc5 carrier", [(T, M.rc5(0, 5, 0x35))], E, "mean carrier", carrier_scale=38 / 36)
    cases += 1
    # 17. SIRC carrier 10 % low
    expect_fail("sirc carrier", [(T, f)], E, "carrier", carrier_scale=0.88)
    cases += 1
    # 18. duty 60 %
    expect_fail("duty", [(T, ok)], E, "duty", duty=0.6)
    cases += 1
    # 19. duty 10 %
    expect_fail("duty low", [(T, ok)], E, "duty", duty=0.1)
    cases += 1
    # 20. carrier pulse during a space
    ch, end = M.reference_transmit([(T, ok)], E)
    c0 = ch[-1][0] + M.cyc(5000)
    ch2 = ch + [(c0, 1, 1), (c0 + 400, 1, 0)]
    rep = M.Receiver().decode(ch2, end)
    assert any("space" in m for _, m in rep.violations), rep.summary()
    cases += 1
    # 21. a mark without carrier (carrier removed from the stop burst)
    ch, end = M.reference_transmit([(T, ok)], E)
    sa, sb = M.runs(ch, end, 1, 0)[-1]
    ch3 = [(c, d, 0 if sa <= c < sb else cr) for c, d, cr in ch]
    rep = M.Receiver().decode(ch3, end)
    assert any("without any carrier" in m for _, m in rep.violations), rep.summary()
    cases += 1
    # 22. carrier starting late within a mark (first 3 carrier periods missing)
    ch, end = M.reference_transmit([(T, ok)], E)
    a0 = next(c for c, d, _ in ch if d == 0)
    ch4 = [(c, d, (0 if a0 <= c < a0 + 3 * 1316 else cr)) for c, d, cr in ch]
    rep = M.Receiver().decode(ch4, end)
    assert any("carrier starts" in m for _, m in rep.violations), rep.summary()
    cases += 1
    # 23. carrier continuing after the mark ended (demod high while LED still on)
    ch, end = M.reference_transmit([(T, ok)], E)
    first_rise_demod = next(c for (c, d, cr), p in zip(ch[1:], ch) if d == 1 and p[1] == 0)
    ch5 = sorted(ch + [(first_rise_demod + 1, 1, 1), (first_rise_demod + 300, 1, 0)])
    rep = M.Receiver().decode(ch5, end)
    assert any("space" in m or "outside" in m for _, m in rep.violations), rep.summary()
    cases += 1
    # 24. trace ends during the trailing gap (< 10 ms)
    ch, end = M.reference_transmit([(T, ok)], T + 70_000.0)
    rep = M.Receiver().decode(ch, end)
    assert any("trace ends" in m for _, m in rep.violations), rep.summary()
    cases += 1
    return cases


if __name__ == "__main__":
    p = test_positive()
    n = test_negative()
    print(f"PASS selftest_ir_model: {p} positive sequences decoded exactly with no violation, "
          f"{n} negative cases each detected")
