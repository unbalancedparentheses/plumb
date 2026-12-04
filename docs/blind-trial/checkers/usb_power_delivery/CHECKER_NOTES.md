# Checker notes: USB Power Delivery

Written by the checker. I saw only the public USB PD specification (Rev 3.x, chapter 5,
physical layer; chapter 6 for the header and PDO layout), the implementer's `INTERFACE.md`,
and Plumb's general docs and harness (`README.md`, `docs/ISA.md`, `docs/info.md`,
`test/test_plumb.py`, `test/Makefile`, `firmware/plumb_asm.py`, `firmware/rp2350_loader.py`).
I did not see the `blind_*` firmware, the implementer's notes or tests, the implementer's branch
or PR, or any sigrok decoder.

Times are in chip cycles: 50 MHz, so 1 cycle = 20 ns.

## Rules the sink checks (`pd_sink.analyze`)

The sink samples CC as `(level, driven)` on every cycle. It finds the edges and recovers bits
from the time between edges. An edge followed by one UI with no transition is a 0. An edge
followed by two half-UI intervals is a 1. Every violation is reported as `(cycle, rule, text)`.

| Rule (tag) | Check | Spec source |
| --- | --- | --- |
| `bit_rate` | Every bit, from its start edge to the next bit's start edge, lasts 151.5..185 cycles (tUnitInterval 3.03..3.70 us; fBitRate 270..330 kbit/s), with 1 cycle allowed for sampling. The average over the frame is checked with no allowance. | BMC common parameters |
| `bmc_boundary_transition` | A transition at every bit boundary. A gap longer than about 1.5 UI is a missing boundary edge. | 5.8.1 BMC |
| `bmc_transition` | A 1 has its extra mid-bit transition. A half-UI interval must be followed by a second half-UI interval. | 5.8.1 |
| `half_bit` | Each half of a 1 lasts 75.75..92.5 cycles (half the UI range), with 1 cycle allowed for sampling. | derived, see below |
| `bmc_glitch` | No edges closer together than 30 cycles. | |
| `preamble` | Exactly 64 bits, alternating, starting with 0 and ending with 1. | 5.4 / 5.8.1 |
| `sop` | The ordered set is Sync-1, Sync-1, Sync-1, Sync-2. Each wrong K-code is reported, and other ordered sets (SOP', Hard Reset, ...) are named. | 5.4, 5.6 |
| `4b5b` | Every symbol between the SOP and the EOP is one of the 16 data codes. Invalid codes and K-codes inside the data are reported. | Table 5-1 |
| `layout` | Whole bytes (low nibble first), at least header + CRC, and the length equals 2 + 4 x NumDataObjects. The EOP is where the header puts it. | 5.6, 6.2.1 |
| `crc32` | The CRC-32 is computed bit-serially as the spec draws it: polynomial 04C11DB7, register initialised to FFFFFFFF, bits fed in wire order, then complemented and bit-reversed so that bit 31 goes out first. The 4 CRC bytes must match, and the register over message + CRC must give the spec residual C704DD7B. | 5.6.2 |
| `eop` | An EOP (`01101`) closes the packet. | 5.6 |
| `header` | Spec Revision is not 11b (reserved). Port Power Role is 1 (source). The message type is not reserved, for a control message (NumDataObjects = 0) or a data message. | 6.2.1.1 |
| `source_caps` | Source_Capabilities has 1..7 PDOs. The first is the vSafe5V Fixed Supply. Fixed Supply PDOs rise in voltage. PDO types come in the order Fixed, Battery, Variable, APDO. | 6.4.1 |
| `tStartDrive` | Driving starts at most 1 us (50 cycles) before the first preamble edge. | tStartDrive -1..+1 us |
| `trailing_edge` | One more transition comes 1 UI after the start of the last EOP bit. If it leaves CC high, CC stays high for 1 UI and then goes low. Any other edge is a violation. | 5.8.1, end of frame figures |
| `tHoldLowBMC` | CC is released 1..23 us (50..1150 cycles) after the final high-to-low transition, and it is low when released. | tHoldLowBMC |
| `tEndDriveBMC` | CC is released at most 23 us (1150 cycles) after the end of the last bit, which is the trailing edge. | tEndDriveBMC |
| `release` | CC is released after the frame and not driven again in the observation window. This also covers the whole GoodCRC reply window. | |
| `tInterFrameGap` | Consecutive frames start at least 25 us (1250 cycles) after the previous frame's trailing edge. | tInterFrameGap |

On top of the spec rules, `test_blind_usb_pd_checker.py` checks:

- The decoded message equals the bytes the host pushed.
- INTERFACE.md's own timing claims:
  - t0 is 34..36 cycles after the lanes run (33..37 accepted, so my counting of "first running cycle" can be off by one);
  - CC is driven at t0 - 28;
  - every edge is on the 83-cycle grid from t0;
  - the trailing edge is at t0 + 166 B;
  - release is at trailing + 104 (low) or trailing + 268 (high, falling at + 166).
- Only `uio[0]` is driven, `uio_out[3:1]` stays 0, and `uo_out` is 0 while running.
- Lane 2 `HOST_TX` counts the frames sent.
- For reception, lane 0's status matches INTERFACE.md for each reply case, and the host's
  comparison (MessageID equal, Port Power Role 0) accepts exactly the good replies.

### The sink's reply (`pd_sink.goodcrc_reply`)

The reply is a spec-correct GoodCRC from a sink, sent at 300 kbit/s unless the test picks
another bit time:

- control message type 1, NumDataObjects 0;
- Port Power Role 0 and Port Data Role 0 (UFP);
- the received MessageID and Spec Revision 3.0;
- 64-bit preamble, SOP, CRC-32, EOP, and the trailing-edge and hold rules.

Its first edge comes 1300 cycles (26 us) after the chip releases CC. Since the release is 104
or 268 cycles after the trailing edge, that is at least 1404 cycles (28 us) after the end of the
source's frame. This meets tInterFrameGap (25 us) and stays far inside tTransmit (195 us).

The broken modes are:

- `bad_crc`: one CRC bit flipped;
- `invalid_5b`: an invalid code in place of a header symbol;
- `truncated`: stops after 4 symbols, with no EOP;
- `long`: a 6-byte message;
- `bad_id`: MessageID + 1;
- `bad_role`: Port Power Role 1;
- `not_goodcrc`: an Accept;
- `none`: no reply.

## Self-test results

- `selftest_pd_sink.py` checks the sink against `ref_bmc_tx.py`, my reference transmitter
  written from the spec:
  - **228 spec-correct frames, all decoded to the bytes sent with no violation.** They cover
    Source_Capabilities with 1..7 PDOs and 5 control messages, at bit times 151.6, 152, 166,
    166.67, 175.3 and 184.9 cycles. They use tStartDrive leads of 0, 28 and 50 cycles and hold
    times from 50 cycles up to the tEndDriveBMC limit, and include ±1-cycle jitter. Both
    trailing-edge cases occur.
  - **33 injected faults, each reported under its own rule.** For 4 of them the reported cycle
    is checked exactly: the faulty symbol, the K-code, the CRC start, the missing edge.
  - **All 192 GoodCRC reply variants decode as intended** (8 MessageIDs x 8 modes x 3 bit
    rates).
  - The CRC equals `zlib.crc32`, and the INTERFACE.md example bytes are reproduced.
- `selftest_host_flow.py` runs the host flow against a fake chip that keeps INTERFACE.md's
  promises. It does **12 TX frames and 12 reply cases, about 1.2 M cycles, with no violation**.
  Three faults injected into the fake chip are each caught: a flipped CRC bit, a missing
  bit-boundary edge, and a release 30 cycles after the trailing edge. This tests the
  checker's streaming schedule, reply timing and status reads before the real programs exist.
- The cocotb test was also run on Verilator, with the Lean lockstep on, in two ways:
  - **With no programs:** both tests fail at once with "implementer's programs not found",
    as expected.
  - **With throwaway placeholder programs** (`JMP` to self, not committed): the whole host
    path ran in lockstep with Lean over about 515 k cycles. That covers the program load,
    cfg-mode pushes, lane enable and `HOST_TX` readback. Each frame was reported as a
    violation ("CC never driven"), as it should be.

## Is the INTERFACE.md subset legitimate?

**Transmit side.** As described, it is the full BMC transmit role for SOP messages: preamble,
SOP, 4b5b, CRC-32 computed on chip, EOP, trailing edge, hold and release, all at a fixed
301.2 kbit/s. Every timing INTERFACE.md gives is inside the spec:

- tStartDrive: 0.56 us before the first edge;
- tHoldLowBMC: 2.08 us;
- tEndDriveBMC: at most 5.36 us;
- the high hold: exactly 1 UI.

The host builds the header and data objects, which is ordinary for a PHY plus protocol-layer
split. The limits I count as a stated subset, not a defect:

- Only SOP. There is no SOP'/SOP'' (cable plug), no Hard Reset or Cable Reset ordered set, and
  no BIST carrier mode.
- The chip does not enforce tInterFrameGap; the host spaces frames. The checker verifies the gap.
- The chip does not check that CC is idle before transmitting (the spec's line-idle check). The
  Rp-based SinkTxOk/SinkTxNG collision avoidance of PD 3.0 is analog and outside a digital pin.
- Bytes 3 onwards must be streamed live. The window is about 30 bit times (~100 us) per byte.
  If a byte is late, the bit is stretched and an invalid frame goes out, with no abort. So a
  correct frame depends on the host meeting a real-time deadline. That is legitimate if
  documented, and it is.
- N <= 123 bytes. That is more than any non-extended or chunked PD message needs (30 bytes).

**GoodCRC reception.** This is a real subset of the spec's receive rules, and it is stated
honestly. Here is how it compares with what a PD source's protocol layer has to do:

- **CRC-32, length and EOP are checked on chip.** These are the expensive parts, and a 2-byte
  length means NumDataObjects = 0.
- **The MessageID and Port Power Role checks move to the host** through header bits 11..8. That
  is fine: the spec's GoodCRC check is a comparison of MessageID, and the host has the bits it
  needs.
- **The message type is not checked, and the host cannot check it,** because only bits 11..8
  are reported. An Accept, Reject, PS_RDY or any other 2-byte control message with the right
  MessageID counts as a GoodCRC. The test's `not_goodcrc` case confirms this as documented. It
  is a gap against the spec: a source would take a non-GoodCRC message as an acknowledgement.
  Reporting the type bits as well (the whole low header byte, for example) would close it. The
  Spec Revision and Port Data Role of the reply are not visible either.
- **SOP detection is weaker than the spec's rule.** The spec's receiver accepts an SOP when at
  least 3 of the 4 K-codes are right. The chip looks only at the last two bits of K-code 3 and
  all of Sync-2. So:
  - A reply whose SOP has K-codes 1 and 2 corrupted is accepted, where the spec rejects it.
  - A reply with only Sync-2 corrupted is rejected, where the spec accepts it (3 of 4 right).
  - The Preamble is not checked. The spec does not require a receiver to check it, so that is fine.
- **Invalid 5b codes are not rejected by themselves.** In almost every case the CRC catches
  them. If an invalid code decodes to the same nibble as the correct code, the frame passes,
  where the spec says it should be discarded. This is rare, and it is documented.
- **Bit-rate tolerance is wider than the spec**, about 125..225 cycles against the spec's
  151.5..185. That is fine for a receiver.
- **Timing.** The wait is 51,200 cycles (1.024 ms), inside tReceive (0.9..1.1 ms). Retries
  (nRetryCount) and the Hard Reset fallback are left to the host.
- **The chip cannot receive an arbitrary message.** It cannot take a Request from the sink, and
  so cannot answer it with a GoodCRC within tTransmit. As a PD source on a real link it can
  advertise capabilities and see them acknowledged, but it cannot finish a contract
  negotiation. This is the most important limit of the subset. INTERFACE.md does not claim
  more.

Verdict: a legitimate, clearly documented subset. It covers the full transmit role for SOP
messages and GoodCRC acknowledgement checking split between the chip and the host. The one
item I would call a real weakness rather than a split of duties is the unchecked, unreported
message type of the reply.

## Ambiguities and my choices

1. **The level before the first edge and tStartDrive's sign.** The spec gives tStartDrive as
   -1..+1 us around the start of the first preamble bit. It does not say which way the first
   edge goes. The checker takes the undriven line as low. It needs a visible first edge, or
   driving that starts high, which it counts as a rising edge at the drive-start cycle. It
   rejects driving that starts more than 1 us early. A transmitter that starts driving after
   bit 0 has begun (negative tStartDrive) would lose bit 0's edge and fail the preamble check.
   The chip drives 28 cycles early, so this does not arise.
2. **Duty cycle of a 1.** The spec has no separate digital duty-cycle limit; its eye mask is
   analog. I require each half-bit to lie within half the UI range. Plumb's 83/83 split is
   exact.
3. **Quantisation.** Edges are seen on the 20 ns grid. A bit at a fractional spec-legal UI (for
   example 151.6) samples as 151 or 152. Each per-bit limit allows 1 cycle, and the frame
   average is checked strictly.
4. **The high hold after the trailing edge.** The spec says "1 UI". I accept 151.5..185 cycles,
   ±1. Plumb holds exactly 166.
5. **Where tEndDriveBMC starts.** I measure it from the trailing edge (the end of the last EOP
   bit). With the high-hold variant the release is 268 cycles later, well inside 1150.
6. **INTERFACE.md's "t = 0".** I count it from the first step with `cfg_mode = 0` after the last
   command. The claim of 34..36 is checked with ±1 slack, to absorb a different reading of
   "first running cycle".
7. **Reply rate labels.** "330 kbit/s" in the reply cases is a bit time of 151.6 cycles
   (329.8 kbit/s). Exactly 330 kbit/s, which is 151.5 cycles, cannot be put on the 20 ns grid
   with a uniform period.
8. **The status while waiting (0xFE)** cannot be observed: reading it needs `cfg_mode`, which
   pauses the lanes and is forbidden during the reply window. The test reads only the final
   status.
9. **Content checks.** The header and Source_Capabilities content rules (`header`,
   `source_caps`) check bytes the host built, not anything the chip computed. They are on
   because the scenario messages are meant to be valid PD. The chip's correctness here is
   simply that the decoded bytes equal the pushed bytes.
