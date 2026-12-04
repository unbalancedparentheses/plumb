# Blind trial: USB Power Delivery, implementer's notes

## Time

- Start: 2026-12-04 21:01:17 UTC (`date -u` after the fetch and checkout).
- End: 2026-12-04 22:03 UTC (`date -u`).
- Wall time: about 1 h 02 min of the 4 hours allowed.

## Outcome: full (transmit), with GoodCRC reception on a stated subset

Transmit, the role asked for, is complete: the chip sends a valid USB PD message with a 64-bit
Preamble, SOP (Sync-1 x3, Sync-2), 4b5b-coded header and data objects, a CRC-32 computed on
chip by the shared codec, EOP, the trailing edge required by section 5.8.1, then holds CC low
for 2 us and releases it. BMC at 166 cycles per bit (301.2 kbit/s) with every edge exactly on
the 83-cycle grid, so the bit rate drift is 0 (pBitRate allows 0.25 %). The host only supplies
the message bytes (`N`, then header and data objects) through lane 3's FIFO, streaming the
bytes beyond the 4-deep FIFO while the frame is on the wire. Tested in lockstep with the Lean
golden model on Verilator: Source_Capabilities with 1 and 4 PDOs and the spec's Appendix A
GoodCRC example (CRC 2FC51328h), decoded by an independent BMC/4b5b/CRC decoder and compared
bit for bit with a reference encoder, including both trailing-edge cases (CC ending low and
ending high). The same two tests also pass on a Yosys gate netlist of `src/`
(`test/Makefile.gate`, random flip-flop power-up), and the whole suite (24 tests) passes on
Verilator. The routed-netlist run and the sigrok check are left to the trial's checker.

GoodCRC reception (asked "where feasible") works, opt-in per frame, but on a subset:

- Checked on chip: SOP end (last 2 bits of Sync-1 and Sync-2), exactly 12 data symbols then
  EOP (so a 2-byte message, NumDataObjects = 0), CRC-32 residual. Reported: header bits 11..8
  (MessageID and PortPowerRole), so the MessageID comparison is done by the host.
- Not checked on chip: the message type (GoodCRC vs another control message), the Preamble
  length, the first K-codes of the SOP, and invalid 5b codes one by one (they decode to some
  nibble and in practice fail the CRC, but a code outside the table that happens to decode to
  the right nibble would pass).
- The far end's bit time may be about 125 to 225 cycles (tested 152, 166, 184: 329, 301 and
  272 kbit/s). Tested: good replies with MessageID 0, 1, 2, 7; a flipped CRC bit, a reply with
  no EOP and no reply all report 0xFF.
- No retry, no tReceive enforcement, no tInterFrameGap enforcement: those are the host's.

Not done: other SOP* types (SOP', SOP''), Hard Reset / Cable Reset signalling, extended
messages longer than 123 bytes, collision avoidance (Rp-based SinkTxOk), and receiving
anything other than a 2-byte control message. The outside sigrok check was not run by me (the
rules keep the decoder away from the implementer).

## Design in one paragraph

Four lanes, 64 words each, all full or nearly: lane 2 is the BMC PHY; it asks for each bit
with an event and the lane holding the bit answers two cycles later on one of two event lines
(lane 1 for the 84 Preamble and SOP bits, lane 3 for the rest; no answer ends the frame).
Lane 3 does the FIFO, CRC-32 (feeding `CODEC_CRC_RAW` one bit at a time), and 4b5b with an
arithmetic formula (`n + (n & 14) + 2` and fix-ups; EOP is the same formula applied to 31).
The CRC is sent by reading `CODEC_CRC_LO` and feeding the CRC its own low bits, which only
shifts it, so the 4 CRC bytes come out of one read instruction. For reception lane 1 slices
the far end's BMC and forwards the bits after the SOP as events; lane 0 decodes 5b to 4b,
checks EOP and the CRC residual and reports. 4b5b alone would not fit with everything else in
one 64-word lane, which is why the work is spread this way.

## Gaps, ambiguities and errors in Plumb's documentation

1. **Event timing is not specified in docs/ISA.md.** I needed: an `EVTOUT` at cycle c is on
   the bus at c+1 only; `WAITEVT` mode 0 passes only if it is executing (stalled) in that cycle;
   `READEVT`/`POLLEVT` read the bus in their own cycle, so a 1-cycle pulse is missed by the
   instruction after the `WAITEVT` that saw it; a lane sees its own events (the bus is the OR
   of all four). I read `lean/Plumb/Spec/ISA.lean` and `System.lean` to find this.
2. **No multi-lane program format.** The assembler and `.pasm` files are one lane each, and the
   deliverable name `blind_<name>.pasm` suggests one file. This protocol needs four lanes, so
   there are four files and INTERFACE.md says which goes where.
3. **`cfg_mode` releases the bidirectional pads.** `uio_oe` is forced to 0 in `cfg_mode`
   (`rtl/tt_um_plumb.sv` comment), and all lanes pause. ISA.md section 5 says lanes pause but
   not that the pads are released. Any status readback (`HOST_TX` is only visible on `uo_out`
   in `cfg_mode`) therefore kills a frame on `uio`, and pauses a receiver while the far end
   keeps talking. There is no way to read a lane's status while lanes run.
4. **`HOST_TX` is one register** (latest byte), with no queue, so a program can report only one
   byte per readback; I folded the reception result into a single byte.
5. **Input crossbar numbering is implicit.** ISA.md gives `log_in = w[19:16]`, `phys_src =
   w[3:0]` but not that logical input k is lane k/4 pin k%4, nor that physical 0..7 are
   `ui_in` and 8..15 are `uio_in` (only implied by `{uio_in, ui_in}` in ARCHITECTURE.md).
6. **Lane 1's default inputs are `ui_in[7:4]`, which include the host SPI pins.** With live
   streaming those inputs toggle while lanes run. Nothing warns about it; a program reading
   pins on lane 1 must remap them.
7. **Shared codec arbitration:** "lowest lane index wins" on same-cycle requests, but not what
   happens to the losing lane's command (dropped? its result?). I avoided the question by
   letting only one lane use the codec at any time.
8. **`SHLC`/`SHRC` wording** ("`carry <- reg[7]; reg <- {reg[6:0], carry}`") reads as if the new
   carry is shifted in; the Lean model shifts in the old carry (a true rotate through carry).
9. **`CODEC_CRC_RAW` returns `carry <- crc[0]`**: of the new CRC (Lean), not stated in ISA.md.
   Also not stated: the CRC register is the raw reflected remainder (no final complement), so
   a transmitter must send `~crc`, and the CRC-32 residue is `DEBB20E3` in this form (stated in
   `Codec.lean`'s header, not in ISA.md).
10. **`HOST_RX` on an empty FIFO**: carry = 0, but the value written to `rd` is not specified.
    Pushing into a full FIFO (overflow) is not specified either.
11. **The test harness silently drops lockstep** when `.lake/build/bin/plumb-golden` is missing
    (`LockstepHarness.__init__`: `enable_golden and GOLDEN_BIN.exists()`), and `make test` does
    not build it. A fresh checkout's `make test` can pass with no Lean comparison at all. I
    built it with `lake build plumb-golden` first.
12. **`test/Makefile` defaults to Icarus** (`SIM ?= icarus`) while the top Makefile's `test`
    passes Verilator; fine, but `make -C test` alone is not the Verilator run.
13. No `WAITPIN` with timeout, and no "jump if carry clear"; both cost words (polling loops),
    which matters a lot at 64 words per lane. Not an error, a limit worth stating in ISA.md
    next to the timing table.

## Files

- `firmware/programs/blind_usb_power_delivery.pasm` (lane 3, 62 words)
- `firmware/programs/blind_usb_power_delivery_phy.pasm` (lane 2, 37 words)
- `firmware/programs/blind_usb_power_delivery_sop.pasm` (lane 1, 64 words)
- `firmware/programs/blind_usb_power_delivery_rx.pasm` (lane 0, 64 words, reception only)
- `test/test_blind_usb_pd.py` (two cocotb tests, in `test/test.py`'s suite): run with
  `nix develop -c make -C test SIM=verilator COCOTB_TEST_FILTER=test_blind_usb_pd`
- `docs/blind-trial/usb_power_delivery/INTERFACE.md`
