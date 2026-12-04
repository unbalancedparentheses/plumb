"""Self-test of the sink model against the pure-Python reference BMC transmitter.

Run: `python3 selftest_pd_sink.py` (or `pytest selftest_pd_sink.py`) in this directory. No
simulator and no Plumb firmware are needed.

1. Spec-correct frames (control messages, Source_Capabilities with 1..7 PDOs, the spec's bit-rate
   extremes, fractional bit times, jitter, both trailing-edge cases, tStartDrive and
   tHoldLowBMC limits) must decode to the bytes sent with no violation.
2. Each fault, injected alone, must be reported under its rule.
3. The GoodCRC replies the sink sends (every mode) must decode back as intended.
"""

from __future__ import annotations

import os
import sys
import zlib

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import pd_spec as S  # noqa: E402
import pd_sink as K  # noqa: E402
import ref_bmc_tx as T  # noqa: E402

PDOS = [
    S.fixed_pdo(5000, 3000, dual_role_data=1, usb_comm=1),
    S.fixed_pdo(9000, 3000),
    S.fixed_pdo(15000, 3000),
    S.fixed_pdo(20000, 5000),
    S.battery_pdo(21000, 5000, 100000),
    S.variable_pdo(21000, 5000, 3000),
    S.pps_apdo(21000, 3300, 5000),
]


def source_caps(n: int, msg_id: int = 0) -> bytes:
    return S.message_bytes(S.make_header(1, n, msg_id, 1, 1), PDOS[:n])


def control(t: int, msg_id: int = 0) -> bytes:
    return S.message_bytes(S.make_header(t, 0, msg_id, 1, 1))


GOOD_MESSAGES = [source_caps(n, n & 7) for n in range(1, 8)] + [
    control(3, 1), control(4, 2), control(6, 3), control(13, 4), control(8, 5)]


def run(msg: bytes, **kw):
    o = T.TxOptions(**kw)
    wave, info = T.transmit(msg, o)
    return K.analyze(wave), info


def test_crc_matches_zlib_and_residual():
    for m in GOOD_MESSAGES:
        assert S.pd_crc32(m) == zlib.crc32(m)
        assert S.crc32_register(m + S.crc_bytes(m)) == S.CRC_RESIDUAL


def test_interface_example_bytes():
    m = S.message_bytes(S.make_header(1, 1, 0, 1, 1), [S.fixed_pdo(5000, 3000)])
    assert m.hex() == "a1112c910100", m.hex()  # INTERFACE.md example: 06 A1 11 2C 91 01 00


def test_good_frames():
    ends = set()
    cases = 0
    for m in GOOD_MESSAGES:
        for ui in (151.6, 152, 166, 166.67, 175.3, 184.9):
            for drive_lead, hold_low in ((0, 50), (50, 960), (28, 104)):
                r, info = run(m, ui=ui, drive_lead=drive_lead, hold_low=hold_low)
                assert r.ok, f"{m.hex()} ui={ui}: {r.report()}"
                assert r.msg == m and r.crc_ok and r.ordered_set == "SOP" and r.preamble_len == 64
                assert r.trailing_edge == info["trailing"] and r.release == info["release"]
                ends.add(r.final_fall != r.trailing_edge)
                cases += 1
        r, _ = run(m, jitter=[0.4, -0.4, 1.0, -1.0, 0])
        assert r.ok, r.report()
        cases += 1
    assert ends == {True, False}, "both trailing-edge cases (high hold and low) must be exercised"
    return cases


def expect(rule: str, msg: bytes = None, **kw):
    msg = msg or source_caps(2, 1)
    r, _ = run(msg, **kw)
    assert set(rule.split("|")) & set(r.rules()), f"expected [{rule}], got:\n{r.report()}"
    assert all(c >= 0 for c, _, _ in r.violations if rule != "release")
    return r


NEGATIVE = {
    "bit rate too fast (UI 150 = 333 kbit/s)": ("bit_rate", dict(ui=150)),
    "bit rate too slow (UI 186 = 269 kbit/s)": ("bit_rate", dict(ui=186.5)),
    "one long bit": ("bit_rate", dict(jitter=[0] * 200 + [25] * 400)),
    # A 1 without its mid-bit edge is a valid-looking 0: only the 4b5b/CRC layer can see it.
    "missing mid-bit transition of a 1": ("4b5b|crc32", dict(drop_mid=[101])),
    "missing mid-bit transition in the preamble": ("preamble|sop", dict(drop_mid=[63])),
    "missing boundary after a 1 (half-UI then 1.5 UI)": ("bmc_transition", dict(drop_boundary=[62])),
    "missing boundary between two 0s (2 UI)": ("bmc_boundary_transition", dict(drop_boundary=[65])),
    "glitch": ("bmc_glitch", dict(extra_edges=[166 * 90 + 40, 166 * 90 + 45])),
    "asymmetric 1": ("half_bit", dict(jitter=[0, 12])),
    "preamble 62 bits": ("preamble", dict(preamble=[i & 1 for i in range(62)])),
    "preamble starts with 1": ("preamble", dict(preamble=[(i + 1) & 1 for i in range(64)])),
    "preamble 66 bits": ("preamble", dict(preamble=[i & 1 for i in range(66)])),
    "SOP K-code 1 wrong": ("sop", dict(ordered_set=(S.RST1, S.SYNC1, S.SYNC1, S.SYNC2))),
    "SOP K-code 3 wrong": ("sop", dict(ordered_set=(S.SYNC1, S.SYNC1, S.SYNC3, S.SYNC2))),
    "SOP K-code 4 wrong": ("sop", dict(ordered_set=(S.SYNC1, S.SYNC1, S.SYNC1, S.SYNC1))),
    "SOP' instead of SOP": ("sop", dict(ordered_set=(S.SYNC1, S.SYNC1, S.SYNC3, S.SYNC3))),
    "invalid 5b code": ("4b5b", dict(symbol_override={5: 0b00000})),
    "K-code inside data": ("4b5b", dict(symbol_override={3: S.SYNC2})),
    "bad CRC": ("crc32", dict(crc=b"\x00\x00\x00\x00")),
    "no EOP": ("eop", dict(eop=False)),
    "no trailing edge": ("trailing_edge", dict(trailing_edge=False)),
    "hold low too short": ("tHoldLowBMC", dict(hold_low=40)),
    "hold low too long": ("tEndDriveBMC", dict(hold_low=1200)),
    "never released": ("release", dict(release=False)),
    "driven too early (tStartDrive)": ("tStartDrive", dict(drive_lead=60)),
}


def test_negative():
    for name, (rule, kw) in NEGATIVE.items():
        expect(rule, **kw)
    # the reported cycle is the start of the offending bit / symbol
    t0 = T.TxOptions().lead + T.TxOptions().drive_lead
    m = source_caps(2, 1)
    r = expect("4b5b", m, symbol_override={5: 0b00000})
    assert (t0 + (84 + 25) * 166, "4b5b") in [(c, ru) for c, ru, _ in r.violations], r.report()
    r = expect("sop", m, ordered_set=(S.SYNC1, S.SYNC1, S.SYNC3, S.SYNC2))
    assert r.violations[0][0] == t0 + (64 + 10) * 166, r.report()
    r = expect("crc32", m, crc=b"\x00\x00\x00\x00")
    assert r.violations[0][0] == t0 + (84 + 10 * len(m)) * 166, r.report()
    r = expect("bmc_boundary_transition", drop_boundary=[65])
    assert r.violations[0][0] == t0 + 64 * 166, r.report()
    # high-hold case needs the frame whose last data level ends low before the trailing edge
    hi = next(m for m in GOOD_MESSAGES if run(m)[0].final_fall != run(m)[0].trailing_edge)
    lo = next(m for m in GOOD_MESSAGES if run(m)[0].final_fall == run(m)[0].trailing_edge)
    expect("trailing_edge", hi, hold_high=100)
    expect("trailing_edge", hi, hold_high=200)
    # layout and header rules
    expect("layout", S.message_bytes(S.make_header(1, 2, 0, 1, 1), PDOS[:1]))
    expect("header", S.message_bytes(S.make_header(1, 1, 0, 1, 1, spec_rev=3), PDOS[:1]))
    expect("header", control(0))
    expect("header", S.message_bytes(S.make_header(3, 0, 0, 0, 1)))  # sink role from a source
    expect("source_caps", S.message_bytes(S.make_header(1, 1, 0, 1, 1), [S.fixed_pdo(9000, 3000)]))
    expect("source_caps", S.message_bytes(S.make_header(1, 2, 0, 1, 1), [PDOS[0], S.fixed_pdo(5000, 1000)]))
    return len(NEGATIVE) + 8, (hi.hex(), lo.hex())


def test_goodcrc_replies():
    for mid in range(8):
        for mode in ("good", "bad_crc", "bad_id", "bad_role", "invalid_5b", "truncated", "long",
                     "not_goodcrc"):
            for ui in (152, 166, 184):
                lv, info = K.goodcrc_reply(mid, mode, ui=ui, lead=10)
                rel = info["release"] if info.get("release") is not None else len(lv)
                trace = [(l, 1 if 10 <= c < rel else 0) for c, l in enumerate(lv)] + [(0, 0)] * 50
                r = K.analyze(trace, expect_power_role=0)
                if mode == "good":
                    assert r.ok, r.report()
                    assert r.msg == T.goodcrc_message(mid) and r.header["type"] == 1
                    assert r.header["msg_id"] == mid and r.header["power_role"] == 0
                elif mode == "bad_crc":
                    assert r.rules() == ["crc32"], r.report()
                elif mode == "bad_id":
                    assert r.ok and r.header["msg_id"] == (mid + 1) & 7
                elif mode == "bad_role":
                    assert r.rules() == ["header"] and r.header["power_role"] == 1
                elif mode == "invalid_5b":
                    assert "4b5b" in r.rules()
                elif mode == "truncated":
                    assert "eop" in r.rules()
                elif mode == "long":
                    assert r.ok and r.header["ndo"] == 1 and len(r.msg) == 6
                elif mode == "not_goodcrc":
                    assert r.ok and r.header["type"] == 3
    assert K.goodcrc_reply(0, "none")[0] == []


if __name__ == "__main__":
    test_crc_matches_zlib_and_residual()
    test_interface_example_bytes()
    n_good = test_good_frames()
    n_neg, which = test_negative()
    test_goodcrc_replies()
    print(f"self-test PASS: {n_good} spec-correct frames clean, {n_neg} injected faults each "
          f"reported under their rule, GoodCRC replies (8 IDs x 8 modes x 3 bit rates) decode as "
          f"intended")
