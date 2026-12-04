"""
Self-test of the CEC checker model against the pure-Python reference initiator.

    python3 -I docs/blind-trial/checkers/cec/selftest_cec_model.py      (or: pytest this file)

Clean runs must give no violation, the right decoded bytes and a status the checker derives
from the wire that agrees with the reference initiator's own result. Each planted fault must
raise the rule that names it. No simulator is needed; the bus loop is event-driven, so the
full-length (ms-scale) frames run in well under a second each.
"""

from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from cec_model import (  # noqa: E402
    BIT_PER_MAX, BIT_PER_MIN, BIT_PER_NOM, CecChecker, CecInitiator, ONE_LOW_MAX, ONE_LOW_MIN,
    START_LOW_MAX, START_LOW_MIN, START_PER_MAX, START_PER_MIN, STATUS_DONE, STATUS_LOST,
    STATUS_NACK_LAST, STATUS_NACK_MID, ZERO_LOW_MAX, ZERO_LOW_MIN, ms, run_bus,
)


def frame_cycles(nblocks: int, sft: float = 7) -> int:
    return int(sft * BIT_PER_NOM) + ms(4.7) + nblocks * 10 * BIT_PER_MAX + 4 * BIT_PER_MAX


def run(dut, others=(), chk=None, *, nblocks=None, until=None):
    chk = chk or CecChecker(address=0)
    until = until or frame_cycles(nblocks or len(dut.msg)) + sum(
        frame_cycles(len(o.msg)) for o in others)
    run_bus(dut, list(others), chk, until)
    return chk


def rules(chk):
    return sorted({v.rule for v in chk.violations})


def clean(chk, dut, data, status, bus_data=None):
    assert not chk.violations, "\n".join(map(str, chk.violations))
    assert len(chk.dut_frames) == 1, chk.dut_frames
    df = chk.dut_frames[0]
    assert df.data == bytes(data), (df.data.hex(), bytes(data).hex())
    assert df.expected_status == status, (hex(df.expected_status or -1), hex(status))
    assert dut.result == status, (dut.result, status)
    bus = chk.frames[-1]
    assert bus.data == bytes(bus_data if bus_data is not None else data), bus.data.hex()


# ------------------------------------------------------------------------------ clean runs
def test_directed_poll_ack():
    d = CecInitiator([0x40])
    clean(run(d), d, [0x40], STATUS_DONE)


def test_directed_16_blocks_ack():
    msg = [0x40, 0x47] + list(b"PLUMB-CEC-TEST")
    d = CecInitiator(msg)
    chk = run(d)
    clean(chk, d, msg, STATUS_DONE)
    assert [b.eom for b in chk.frames[0].blocks] == [0] * 15 + [1]
    assert all(b.ack_line == 0 for b in chk.frames[0].blocks)


def test_directed_nack_mid():
    chk = CecChecker(0)
    chk.nack_blocks = {2}
    d = CecInitiator([0x40, 0x64, 0x41, 0x42, 0x43])
    run(d, chk=chk)
    clean(chk, d, [0x40, 0x64, 0x41], STATUS_NACK_MID)
    assert chk.frames[0].end_reason == "nack"


def test_directed_nack_last():
    chk = CecChecker(0)
    chk.nack_blocks = {1}
    d = CecInitiator([0x40, 0x36])
    run(d, chk=chk)
    clean(chk, d, [0x40, 0x36], STATUS_NACK_LAST)


def test_absent_destination_nack_header():
    d = CecInitiator([0x45, 0x8F, 0x00])
    clean(run(d), d, [0x45], STATUS_NACK_MID)


def test_broadcast_accept_and_inversion():
    chk = CecChecker(0)
    chk.nack_blocks = {0, 1, 2}         # directed policy must not matter for broadcast
    d = CecInitiator([0x4F, 0x82, 0x10, 0x00])
    run(d, chk=chk)
    clean(chk, d, [0x4F, 0x82, 0x10, 0x00], STATUS_DONE)
    assert all(b.ack_line == 1 for b in chk.frames[0].blocks)


def test_broadcast_reject():
    chk = CecChecker(0)
    chk.reject_blocks = {1}
    d = CecInitiator([0x4F, 0x82, 0x10, 0x00])
    run(d, chk=chk)
    clean(chk, d, [0x4F, 0x82], STATUS_NACK_MID)


def test_broadcast_reject_last():
    chk = CecChecker(0)
    chk.reject_blocks = {0}
    d = CecInitiator([0x4F])
    run(d, chk=chk)
    clean(chk, d, [0x4F], STATUS_NACK_LAST)


def test_arbitration_dut_loses():
    d = CecInitiator([0x40, 0x04])
    comp = CecInitiator([0x30], start_on_line_fall=True, name="competitor")
    chk = run(d, [comp], nblocks=2)
    assert not chk.violations, "\n".join(map(str, chk.violations))
    df = chk.dut_frames[0]
    assert df.expected_status == STATUS_LOST and d.result == STATUS_LOST
    assert df.stop_at == 1 and d.lost_at == 1        # 0100 vs 0011: second address bit
    assert comp.result == STATUS_DONE
    assert chk.frames[0].data == bytes([0x30])


def test_arbitration_dut_wins():
    d = CecInitiator([0x40, 0x9F])
    comp = CecInitiator([0x50, 0x00], start_on_line_fall=True, name="competitor")
    chk = run(d, [comp])
    clean(chk, d, [0x40, 0x9F], STATUS_DONE)
    assert comp.result == STATUS_LOST and comp.lost_at == 3


def test_timing_at_window_edges():
    for kw in (dict(start_low=START_LOW_MIN, start_period=START_PER_MIN, one_low=ONE_LOW_MIN,
                    zero_low=ZERO_LOW_MAX, bit_period=BIT_PER_MIN),
               dict(start_low=START_LOW_MAX, start_period=START_PER_MAX, one_low=ONE_LOW_MAX,
                    zero_low=ZERO_LOW_MIN, bit_period=BIT_PER_MAX)):
        d = CecInitiator([0x40, 0xA5, 0x0F], **kw)
        clean(run(d), d, [0x40, 0xA5, 0x0F], STATUS_DONE)


def test_two_frames_same_initiator_sft7():
    chk = CecChecker(0)
    d1 = CecInitiator([0x40, 0x01])
    end = run_bus(d1, [], chk, 3_600_000)  # ~250k cycles after its final bit
    # The checker's clock keeps running: second frame by the same initiator after 7 periods
    d2 = CecInitiator([0x40, 0x02], start_at=chk.frames[0].final_bit_fall + 7 * BIT_PER_NOM)
    run_bus(d2, [], chk, end + frame_cycles(2), start=end)
    assert not chk.violations, "\n".join(map(str, chk.violations))
    assert [f.data for f in chk.frames] == [b"\x40\x01", b"\x40\x02"]
    assert chk.dut_frames[1].sft == 7 * BIT_PER_NOM, chk.dut_frames[1].sft


def test_follower_ack_timing():
    """The follower's own asserted bit (Figure 5): low from the bit's leading edge, released at
    1.5 ms (T6..T7 = 1.3..1.7 ms); nothing driven for a broadcast it accepts."""
    tr = []
    chk = CecChecker(0)
    run_bus(CecInitiator([0x40, 0x9F]), [], chk, frame_cycles(2), trace=tr)
    acks = []
    for i, (c, line, dut_low, f_low) in enumerate(tr):
        if f_low and not tr[i - 1][3]:
            fall = max(tr[j][0] for j in range(1, i + 1) if tr[j][1] == 0 and tr[j - 1][1] == 1)
            rel = next(t for t, _, _, fl in tr[i:] if not fl)
            acks.append((c - fall, rel - fall))
    assert len(acks) == 2, acks
    for start, rel in acks:
        assert 0 < start <= 1, start               # within T1 = 0.35 ms, and before the DUT lets go
        assert ms(1.3) <= rel <= ms(1.7), rel
    tr = []
    run_bus(CecInitiator([0x4F, 0x36]), [], CecChecker(0), frame_cycles(2), trace=tr)
    assert not any(f for _, _, _, f in tr)


# ------------------------------------------------------------------------------ planted faults
def faulty(rule, msg=(0x40, 0x44, 0x41), chk=None, others=(), **kw):
    d = CecInitiator(list(msg), **kw)
    chk = run(d, others, chk, nblocks=len(msg) + 2)
    assert rule in rules(chk), f"expected {rule}, got {rules(chk)}"
    for v in chk.violations:
        assert v.cycle > 0
    return chk


def test_fault_start_low_short():
    faulty("dut.start_low", start_low=ms(3.4))


def test_fault_start_low_long():
    faulty("dut.start_low", start_low=ms(4.0), start_period=ms(4.6))


def test_fault_start_period():
    faulty("dut.start_period", start_period=ms(4.8))


def test_fault_one_low():
    faulty("dut.bit_low", one_low=ms(0.9))


def test_fault_zero_low():
    faulty("dut.bit_low", zero_low=ms(1.2))


def test_fault_bit_period_short():
    faulty("dut.bit_period", bit_period=ms(2.0))


def test_fault_bit_period_long():
    faulty("dut.bit_period", bit_period=ms(2.8))


def test_fault_holds_line_through_ack():
    faulty("dut.ack_release", ack_low=ms(1.5))


def test_fault_no_eom():
    chk = faulty("dut.truncated", force_eom={2: 0})
    assert "line.truncated" in rules(chk)


def test_fault_data_after_eom():
    chk = faulty("dut.must_stop", force_eom={0: 1})
    assert "line.after_end" in rules(chk)


def test_fault_continues_after_nack():
    chk = CecChecker(0)
    chk.nack_blocks = {1}
    faulty("dut.must_stop", chk=chk, ignore_nack=True)


def test_fault_continues_after_losing():
    comp = CecInitiator([0x30], start_on_line_fall=True)
    faulty("dut.must_stop", others=[comp], ignore_loss=True)


def test_fault_sft_too_short():
    chk = CecChecker(0)
    d1 = CecInitiator([0x40])
    end = run_bus(d1, [], chk, 2_400_000)
    d2 = CecInitiator([0x40], start_at=chk.frames[0].final_bit_fall + 6 * BIT_PER_NOM)
    run_bus(d2, [], chk, end + frame_cycles(1), start=end)
    assert "dut.sft" in rules(chk), rules(chk)


def test_fault_start_while_busy():
    other = CecInitiator([0x30, 0x44, 0x01], start_at=1000)
    d = CecInitiator([0x40], start_at=1000 + ms(10))
    chk = run(d, [other], until=frame_cycles(5))
    assert "dut.sft" in rules(chk), rules(chk)


def test_violation_cycle_is_reported():
    d = CecInitiator([0x40], start_at=900_000, start_low=ms(3.4))
    chk = run(d)
    v = [v for v in chk.violations if v.rule == "dut.start_low"][0]
    assert v.cycle == 900_000 + ms(3.4), v


ALL = [v for k, v in sorted(globals().items()) if k.startswith("test_")]

if __name__ == "__main__":
    import time
    fails = 0
    t0 = time.time()
    for fn in ALL:
        try:
            fn()
            print(f"PASS {fn.__name__}")
        except AssertionError as e:
            fails += 1
            print(f"FAIL {fn.__name__}: {e}")
    print(f"{len(ALL) - fails}/{len(ALL)} passed in {time.time() - t0:.1f} s")
    sys.exit(1 if fails else 0)
