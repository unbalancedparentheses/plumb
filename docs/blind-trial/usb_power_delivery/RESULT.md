# Blind trial, usb_power_delivery: judge's result

Judge run on 2026-12-04 (22:21 to 22:55 UTC), branch `blind/usb_power_delivery-judge` =
`origin/main` (`e86a75d`) + `origin/blind/usb_power_delivery` (`8b90426`, PR #37) +
`origin/blind/usb_power_delivery-checker` (`cb2643c`, PR #45), merged without conflicts. `src/` is
identical to main's (`git diff --quiet origin/main HEAD -- src/`). Toolchain: `nix develop`
(Verilator 5.054, cocotb 2.1.0, Yosys 0.71). `plumb-golden` was built with
`nix develop -c lake build plumb-golden` before the runs; the checker's test asserts the Lean
process is running (`h.proc is not None`), so lockstep is on in every run below.

No harness or integration fix was needed or made. The implementer's firmware and the checker's
model, host driver and test are untouched.

## Outcome: subset (transmit)

| Criterion | `test_pd_source_messages` (TX, lanes 1-3) | `test_pd_goodcrc_reception` (lanes 0-3) |
| --- | --- | --- |
| 1. RTL, Verilator, Lean lockstep | **PASS**, 0 violations | **FAIL**: 1 spec violation (`crc32`, cycle 85784) and 2 interface errors on the same frame |
| 2. Gate level (Yosys netlist of current `src/`) | **PASS**, 0 violations | **FAIL**, the same violation at the same cycle |
| 3. `sigrok-cli -P usb_power_delivery` (pinned decoder) | **PASS**: 12/12 frames decoded to the pushed message, CRC OK; negative controls rejected | 12/13 source frames OK; the 13th is the failing frame, which sigrok also reports as `Bad CRC` |

**The subset that meets all three criteria** is the transmit role as INTERFACE.md describes it
with lanes 1-3 (`blind_usb_power_delivery_sop.pasm`, `_phy.pasm`, `blind_usb_power_delivery.pasm`,
lane mask `0b1110`): a USB PD source sending SOP messages (64-bit Preamble, SOP, 4b5b, CRC-32
computed on chip, EOP, trailing edge, hold low, release) at 301.2 kbit/s, every edge on the
83-cycle grid; the host builds header and data objects and streams bytes 3 onward live. Not in
the subset: SOP'/SOP'', Hard Reset / Cable Reset, BIST, collision avoidance, tInterFrameGap
enforcement (the host spaces frames), and **all reception**.

**GoodCRC reception is excluded because it fails criterion 1 as written.** It is not a harness
problem; the failure is in the firmware, and sigrok sees it on the wire too. With lane 0's
receiver loaded and lanes 0-3 enabled (INTERFACE.md's reception setup), any frame sent *without*
a reception request leaves lane 0 stuck waiting for received bits; on the next frame it takes
the transmitter's own bit-handoff events as received bits and feeds them into the shared CRC
unit while lane 3 is computing that frame's CRC, so the next frame goes out with a wrong CRC-32.
INTERFACE.md says reception is opt-in per frame and "a host that never asks for it sees exactly
the transmitter described above"; the checker's test sends exactly such a frame first. The
judge's diagnostic (below) shows the 12 reply cases all pass when every frame requests
reception, so the receiver itself works on its own stated subset; but that is not the checker's
test, and it is recorded only to locate the fault.

Even if the defect were fixed, reception would remain a narrow subset, as the checker notes:
the message type of the reply is not checked on chip and not reported to the host (an Accept with
the right MessageID counts as a GoodCRC; the test's `not_goodcrc` case confirms it), the SOP
match uses only the last 2 bits of Sync-1 and Sync-2 (weaker than the spec's 3-of-4 K-codes rule,
and different in both directions), invalid 5b codes are not rejected by themselves (only through
the CRC), and the chip cannot receive anything longer than 2 bytes, so it cannot receive a
Request and cannot complete a PD contract.

## 1. RTL (Verilator, Lean lockstep)

```
nix develop -c lake build plumb-golden
PLUMB_CAPTURE_DIR=$PWD/build/captures_rtl \
PYTHONPATH=$PWD/docs/blind-trial/checkers/usb_power_delivery \
  nix develop -c make -C test SIM=verilator COCOTB_TEST_MODULES=test_blind_usb_pd_checker
```

(the README's command; the four programs are already in `firmware/programs/` after the merge, so
its copy step is not needed.) Wall time 8 min 18 s.

### `test_pd_source_messages`: PASS

```
Source_Capabilities x1 PDO: 6 bytes a1112c910106 | t0=+34 preamble=64 SOP crc_ok=True trailing@42224 low release@42328 streamed=3 violations=0
Source_Capabilities x2 PDO: 10 bytes ... | t0=+35 ... crc_ok=True trailing@82198 high-hold release@82466 streamed=7 violations=0
Source_Capabilities x3 PDO: 14 bytes ... | t0=+36 ... crc_ok=True trailing@128977 high-hold release@129245 streamed=11 violations=0
Source_Capabilities x4 PDO: 18 bytes ... | t0=+36 ... crc_ok=True trailing@182396 low release@182500 streamed=15 violations=0
Source_Capabilities x5 PDO: 22 bytes ... | t0=+35 ... crc_ok=True trailing@242290 high-hold release@242558 streamed=19 violations=0
Source_Capabilities x6 PDO: 26 bytes ... | t0=+36 ... crc_ok=True trailing@308989 low release@309093 streamed=23 violations=0
Source_Capabilities x7 PDO: 30 bytes ... | t0=+35 ... crc_ok=True trailing@382163 low release@382267 streamed=27 violations=0
Accept: 2 bytes a30f | t0=+35 ... crc_ok=True trailing@408793 low release@408897 streamed=0 violations=0
PS_RDY: 2 bytes a601 | t0=+35 ... crc_ok=True trailing@435423 high-hold release@435691 streamed=0 violations=0
Reject: 2 bytes a403 | t0=+36 ... crc_ok=True trailing@462218 low release@462322 streamed=0 violations=0
Soft_Reset: 2 bytes ad05 | t0=+35 ... crc_ok=True trailing@488848 high-hold release@489116 streamed=0 violations=0
Get_Sink_Cap: 2 bytes a807 | t0=+36 ... crc_ok=True trailing@515643 high-hold release@515911 streamed=0 violations=0
PASS test_pd_source_messages: 517479 cycles, RTL and Lean in lockstep on every cycle
```

Violations: **none**, under all of the sink's rules (bit rate, BMC transitions, half bits,
preamble, SOP, 4b5b, layout, CRC-32 and residual, EOP, header, Source_Capabilities content,
tStartDrive, trailing edge, tHoldLowBMC, tEndDriveBMC, release, tInterFrameGap) and the
INTERFACE.md timing claims (t0 34..36, drive at t0 - 28, 83-cycle grid, release offsets), the
pin checks (only `uio[0]`) and the lane 2 frame count. Both trailing-edge cases occur.

### `test_pd_goodcrc_reception`: FAIL

```
no reception requested, lanes 0-3 enabled: 14 bytes a1312c9101062cd102002cc10300 | t0=+34 ... crc_ok=True ... violations=0
good GoodCRC, 300 kbit/s: 6 bytes a1112c910106 | t0=+35 preamble=64 SOP crc_ok=False trailing@93254 high-hold release@93522 streamed=3 violations=1
    reply=good ui=166.0: lane 0 status 0xff (expected 0x00), host rejects
good GoodCRC, 330 kbit/s ... violations=0      reply=good ui=151.6: lane 0 status 0x02 (expected 0x02), host accepts
good GoodCRC, 270 kbit/s ... violations=0      reply=good ui=185.0: lane 0 status 0x04 (expected 0x04), host accepts
good GoodCRC, fractional 300 kbit/s ... violations=0   reply=good ui=166.67: status 0x0e (expected 0x0e), accepts
GoodCRC with a corrupted CRC ... violations=0  reply=bad_crc: status 0xff (expected 0xff), host rejects
GoodCRC with an invalid 5b code ... violations=0   reply=invalid_5b: status 0xff (expected 0xff), rejects
GoodCRC cut off before EOP ... violations=0    reply=truncated: status 0xff (expected 0xff), rejects
reply with a data object (not 2 bytes) ... violations=0   reply=long: status 0xff (expected 0xff), rejects
GoodCRC with the wrong MessageID ... violations=0   reply=bad_id: status 0x04 (expected 0x04), rejects
GoodCRC from a source (Port Power Role 1) ... violations=0   reply=bad_role: status 0x05 (expected 0x05), rejects
no GoodCRC at all ... violations=0             reply=none: status 0xff (expected 0xff), rejects
Accept instead of GoodCRC (type not checked on chip) ... violations=0   reply=not_goodcrc: status 0x0a (expected 0x0a), accepts
ERROR good GoodCRC, 300 kbit/s: spec violations on CC:
        cycle 85784: [crc32] CRC-32 dff7ec8d != expected ef8b4fd8
ERROR good GoodCRC, 300 kbit/s: lane 0 status 0xff, expected 0x00
ERROR good GoodCRC, 300 kbit/s: host rejects the reply
** test_blind_usb_pd_checker.test_pd_source_messages     PASS
** test_blind_usb_pd_checker.test_pd_goodcrc_reception   FAIL
** TESTS=2 PASS=1 FAIL=1 SKIP=0
```

Every violation reported: **one**, `[crc32]` at cycle 85784 (the CRC field of the second frame
of the test, `Source_Capabilities` with 1 PDO, MessageID 0). Plus two interface errors on the
same frame that follow from it (the sink, seeing a bad CRC, still sends its GoodCRC; lane 0 reports
`0xFF` instead of `0x00`, and the host rejects). No lockstep divergence: RTL and Lean agree on
every cycle, so the wrong CRC is what the firmware computes on the Lean model as well. The same
message passed in `test_pd_source_messages` (frame 1, CRC `d84f8bef`) and is decoded by sigrok
with `Bad CRC 8decf7df != d84f8bef` here (section 3).

**Cause** (from the firmware and confirmed by the diagnostic): `blind_usb_power_delivery_rx.pasm`
(lane 0) leaves `r_tx` when the bit hand-off ends ("our frame is over"), resets the CRC unit and
waits at `r_poll` for the bits lane 1 forwards after a reply's SOP. Lane 1 forwards bits, or the
end code 3 that sends lane 0 back to `r_idle`, only when the host pushed the per-frame reception
byte into lane 1's FIFO; without it lane 1 returns to idle and sends nothing. Lane 0 then stays in
`r_poll`. On the next frame the event bus carries lane 2's bit requests (event 4) and the
answers of lanes 1 and 3 (events 1 and 2); lane 0 reads them as received bits, decodes symbols
and executes `CODEC_CRC_RAW` on the shared CRC unit, which lane 3 is using for the frame's CRC
(lane 0 has priority on the codec). The frame goes out with a wrong CRC-32 and lane 0's status is
garbage until a requested reply resets it.

### Judge's diagnostic (not a pass criterion)

`docs/blind-trial/usb_power_delivery/judge_diag/test_judge_pd_diag.py` reuses the checker's
start-up, host, sink model and checks unchanged and only changes the frame sequence:

```
PYTHONPATH=$PWD/docs/blind-trial/checkers/usb_power_delivery:$PWD/docs/blind-trial/usb_power_delivery/judge_diag \
  nix develop -c make -C test SIM=verilator COCOTB_TEST_MODULES=test_judge_pd_diag
```

```
PASS diag_rx_suite_without_leading_unrequested_frame: 714245 cycles, RTL and Lean in lockstep on every cycle
unrequested frame 0: 14 bytes ... crc_ok=True ... violations=0
unrequested frame 1: 6 bytes a1132c910106 ... crc_ok=False ... violations=1   cycle 85720: [crc32] CRC-32 bfa42cf7 != expected 8fd88fa2
unrequested frame 2: 2 bytes a305 ... crc_ok=False ... violations=1          cycle 112350: [crc32] CRC-32 0ff33895 != expected 5a0999b4
** TESTS=2 PASS=1 FAIL=1
```

- The checker's 12 reply cases, without the leading unrequested frame: all pass (all statuses as
  INTERFACE.md says, no violation).
- Lanes 0-3 enabled and no frame requesting reception: every frame after the first has a wrong
  CRC-32. So the defect is "a frame without a reception request, with lane 0 running, corrupts
  every later frame until a requested reply resets lane 0"; INTERFACE.md promises the opposite.

## 2. Gate level

### Netlist provenance

- **Routed netlist: does not match current `src/`, not used.** The only published routed netlist
  is the Tiny Tapeout CI release `layout-cb02e83` (`tt_um_plumb.v.gz`, the one
  `test/run_routed_equiv.sh` pins; `gh release list` shows no newer one). Since `cb02e83`, `src/`
  has changed: `git diff --stat cb02e83 HEAD -- src/` gives `src/PlumbCore.sv | 527 +++--` and
  `src/PlumbEthTxStep.sv | 596 +++` (the 10BASE-T serializer, `6a10754`).
  `test/gate_level_netlist.v` does not exist and `PDK_ROOT` is not set, so the README's
  `GATES=yes` route could not run.
- **Netlist used:** `build/yosys/tt_um_plumb_gates.v`, generated exactly as step [1/6] of
  `test/run_yosys_checks.sh` (the netlist `make gate-sim` / `test/Makefile.gate` reads), from this
  branch's `src/` (identical to `origin/main` `e86a75d`):

  ```
  nix develop -c yosys -p "read_verilog -sv src/PlumbPinXbar.sv src/PlumbEventXbar.sv \
    src/PlumbCodecStep.sv src/PlumbRxFifo.sv src/PlumbEthTxStep.sv src/PlumbLaneStep.sv \
    src/PlumbCore.sv src/tt_um_plumb.sv; hierarchy -check -top tt_um_plumb; \
    synth -top tt_um_plumb; stat -top tt_um_plumb; write_verilog -noattr build/yosys/tt_um_plumb_gates.v"
  ```

  Yosys 0.71; 32,131 cells (generic Yosys cells, `simcells.v`); sha256
  `b2382648dfc2c513ef51993b3fae80915d11cc588cd93769459e0e5701caf60c` (the same netlist the lpc
  judge used: `src/` has not changed since). `test/Makefile.gate` simulates it with Verilator
  `--x-initial unique --x-assign unique` (random power-up flop state). This is a synthesized gate
  netlist, not the IHP-mapped, placed and routed one.

### Run

```
PLUMB_CAPTURE_DIR=$PWD/build/captures_gate \
PYTHONPATH=$PWD/docs/blind-trial/checkers/usb_power_delivery \
COCOTB_RESULTS_FILE=$PWD/build/results_gate.xml \
  nix develop -c make -C test -f Makefile.gate COCOTB_TEST_MODULES=test_blind_usb_pd_checker
```

Wall time 24 min 25 s (both tests run in full; no reduced run). Result: **identical to RTL**.

```
PASS test_pd_source_messages: 517479 cycles, RTL and Lean in lockstep on every cycle
...
ERROR good GoodCRC, 300 kbit/s: spec violations on CC:
        cycle 85784: [crc32] CRC-32 dff7ec8d != expected ef8b4fd8
ERROR good GoodCRC, 300 kbit/s: lane 0 status 0xff, expected 0x00
ERROR good GoodCRC, 300 kbit/s: host rejects the reply
** test_blind_usb_pd_checker.test_pd_source_messages     PASS
** test_blind_usb_pd_checker.test_pd_goodcrc_reception   FAIL
** TESTS=2 PASS=1 FAIL=1 SKIP=0
```

Every frame line (t0, trailing edge, release, statuses) is the same as in the RTL run, and the
gate-level pin captures are byte-identical to the RTL ones (`cmp` on both VCDs). Lean lockstep
was on (the same harness and assertion).

## 3. Outside decoder (sigrok)

- `sigrok-cli` 0.8.0 from `nix shell nixpkgs#sigrok-cli`, libsigrokdecode store path
  `/nix/store/8h0zcrjf…-libsigrokdecode-0.5.3-unstable-2024-10-01`. Its
  `decoders/usb_power_delivery/` is byte-identical to libsigrokdecode commit
  `71f451443029322d57376214c330b518efd84f88` (`diff -r` against the GitHub tarball of that commit;
  across all decoders the only difference is the non-Python `edid/config`). So the decoder used
  **is** the pinned one (`pd.py` sha256 `8b2b2c51…24770e`).
- Capture: `PLUMB_CAPTURE_DIR` (`test/pin_capture.py`), `test_pd_source_messages.vcd` and
  `test_pd_goodcrc_reception.vcd` from the RTL run above.
- Script: `docs/blind-trial/usb_power_delivery/judge_sigrok_pd.py` (added by the judge), built on
  `scripts/sigrok_check.py`'s own `read_capture`, `run_segments` and `write_vcd`: only `ui7 = 0`
  stretches, one sample per chip cycle, `-I vcd:downsample=20`, decoder
  `usb_power_delivery:cc1=p.cc`. CC is the capture's `uio0`, the bus view: `uio_out[0]` while the
  chip drives it, `uio_in[0]` (the checker's far end: its GoodCRC replies, else 0) otherwise. The
  expected messages are the checker's own lists (`pd_host.tx_messages()`, `RX_CASES`,
  `pd_sink.goodcrc_reply`). A frame counts as decoded correctly only if the decoder reports `SOP`,
  the header and every data object equal to the pushed bytes, a CRC field equal to
  `zlib.crc32(message)`, `EOP`, no warning (`Bad CRC`, `No EOP`, `Truncated`, `No start of
  packet`) and no invalid 5b symbol. The decoder has no "CRC OK" annotation; it warns `Bad CRC` on
  a mismatch, so "CRC OK" means no such warning and the CRC field equal to `zlib.crc32`.
- `nix shell nixpkgs#sigrok-cli -c nix develop -c python3 -I docs/blind-trial/usb_power_delivery/judge_sigrok_pd.py build/captures_rtl` (it ends `RESULT: FAIL`, because of the reception-test frame below; the TX capture alone passes)

**One addition to the waveform, stated because it is the only one: 1.2 ms of idle line is
appended to each run segment.** The decoder emits a packet only when the gap after its last edge
exceeds 3 of its UIs, and the wait that ends that gap is its 1 ms `skip` condition. The checker's
host enters `cfg_mode` 1500 cycles (30 us) after a TX-only frame, so each segment ends 30 us
after the frame and, without the pad, the decoder emits **nothing** (checked: 0 packets from the
12 TX segments). While `cfg_mode` is on, the chip forces `uio_oe = 0` and the checker's far end
holds `uio_in[0] = 0`, so the real line is idle at the same level; the pad reproduces that.
Cross-check: decoding the whole TX capture as one piece (no segmentation, no pad) gives the
first 11 frames, all correct; the 12th is not emitted because the capture ends less than 1 ms
after it. The pad cannot hide a failure: it adds no edges.

libsigrok's VCD reader prints "Suspiciously low overall change rate ... Suggest higher downsample
value" for every segment; CC changes at most every 83 samples, so this is expected at one sample
per chip cycle and does not affect the decode.

### `test_pd_source_messages`: PASS

```
packets decoded: 12, packets expected: 12
[0] Source_Capabilities x1 PDO: (r3) SRC[0]: SOURCE CAP | SOP H:11a1 data=['0601912c'] CRC:d84f8bef EOP=True warn=[] badsym=0 -> OK
      [1] [Fixed] 5V 3A (15W) [comm_cap] [dual_role_data]
[1] Source_Capabilities x2 PDO: (r3) SRC[1]: SOURCE CAP | SOP H:23a1 data=['0601912c', '0002d12c'] CRC:e98fb668 ... -> OK
...
[6] Source_Capabilities x7 PDO: (r3) SRC[6]: SOURCE CAP | SOP H:7da1 data=['0601912c', '0002d12c', '0003c12c', '0004b12c', '000641f4', '9a41912c', 'c1a42164'] CRC:4f973e68 EOP=True warn=[] badsym=0 -> OK
      [1] [Fixed] 5V 3A (15W) [comm_cap] [dual_role_data]
      [2] [Fixed] 9V 3A (27W)
      [3] [Fixed] 12V 3A (36W)
      [4] [Fixed] 15V 3A (45W)
      [5] [Fixed] 20V 5A (100W)
      [6] [Variable] 5/21V 3A
      [7] [Programmable|PPS] 3.3/21V 5A
[7] Accept: (r3) SRC[7]: ACCEPT | SOP H:0fa3 data=[] CRC:544ce044 EOP=True warn=[] badsym=0 -> OK
[8] PS_RDY: (r3) SRC[0]: PS RDY | SOP H:01a6 data=[] CRC:ce833906 ... -> OK
[9] Reject: (r3) SRC[1]: REJECT | SOP H:03a4 data=[] CRC:12bb3aa8 ... -> OK
[10] Soft_Reset: (r3) SRC[2]: SOFT RESET | SOP H:05ad data=[] CRC:2a1a24d4 ... -> OK
[11] Get_Sink_Cap: (r3) SRC[3]: GET SINK CAP | SOP H:07a8 data=[] CRC:b963b1bd ... -> OK
source frames decoded to the expected message with CRC OK: 12/12
```

Message types, roles, MessageIDs (0..7, wrapping), all 28 PDOs (Fixed, Variable and PPS, with
voltage, current and flags) and the CRC of every frame are as pushed.

### `test_pd_goodcrc_reception`: the failing frame is visible to sigrok

```
packets decoded: 24, packets expected: 24
[0] no reception requested: (r3) SRC[0]: SOURCE CAP | SOP H:31a1 data=[3 PDOs] CRC:fe37f0a9 ... -> OK
[1] good GoodCRC, 300 kbit/s: (r3) SRC[0]: SOURCE CAP | SOP H:11a1 data=['0601912c'] CRC:8decf7df EOP=True warn=['Bad CRC 8decf7df != d84f8bef'] -> DIFFERS
[2]   far end reply (good, ui=166.0): (r3) SNK[0]: GOOD CRC | SOP H:0081 CRC:6341bbf5 EOP=True warn=[] -> OK (as intended)
...
[10]  far end reply (bad_crc, ui=166.0): (r3) SNK[3]: GOOD CRC | ... warn=['Bad CRC 8a220ec0 != 8a221ec0'] -> DIFFERS (as intended)
[12]  far end reply (invalid_5b, ui=166.0): ... badsym=1, Bad CRC -> DIFFERS (as intended)
[14]  far end reply (truncated, ui=166.0): ... 'Truncated', 'No EOP' -> DIFFERS (as intended)
[16]  far end reply (long, ui=166.0): (r3) SNK[6]: SINK CAP | SOP H:1c84 data=['12345678'] ... -> OK (as intended)
[20]  far end reply (bad_role, ui=166.0): (r3) SRC/UFP[2]: GOOD CRC ... -> OK (as intended)
[23]  far end reply (not_goodcrc, ui=166.0): (r3) SNK[5]: ACCEPT ... -> OK (as intended)
source frames decoded to the expected message with CRC OK: 12/13
```

The other 12 source frames decode correctly; frame [1] carries the wrong CRC the checker found
(`8decf7df` is the byte-reversed form of the checker's `dff7ec8d`). As a by-product, the
checker's far-end replies decode as the checker says they are built: good GoodCRCs at 151.6,
166, 166.67 and 185 cycles per bit clean, the three deliberately malformed ones flagged.

### Negative controls: PASS (both captures)

Applied to the first frame of each capture (the first `Source_Capabilities`):

- **A, one bit flipped** (judge's, the strict one): wire bit 104, a 0 inside the first PDO,
  made a 1 (a mid-bit edge added and the rest of the frame inverted, which is what BMC requires;
  BMC is polarity-free, so every other bit decodes the same). TX capture: the decoder reports
  data `0601912d` instead of `0601912c` and `Bad CRC d84f8bef != 60f3ec8a`; reception capture:
  `0601912d`, `Bad CRC fe37f0a9 != 6592bcc6`. Decoded differently and rejected.
- **B, `scripts/sigrok_check.py`'s generic corruption** (one 166-cycle window inverted, starting
  half a bit after a mid-frame edge): an invalid symbol and `Bad CRC` in both captures. Decoded
  differently and rejected.

### Gate-level captures

`judge_sigrok_pd.py build/captures_gate` prints output identical to the RTL run (`diff` empty),
as it must, since the VCDs are byte-identical.

## Implementer

- Wall time (NOTES.md): start 2026-12-04 21:01:17 UTC, end 22:03 UTC, **about 1 h 02 min** of the
  4 h limit (last commit `8b90426` at 22:02:05 UTC).
- Programs: lane 3 `blind_usb_power_delivery.pasm` 62/64 words, lane 2 `_phy.pasm` 37, lane 1
  `_sop.pasm` 64, lane 0 `_rx.pasm` 64 (reception only).
- Self-declared outcome: "full (transmit), with GoodCRC reception on a stated subset". The judge
  confirms the transmit part; the reception part fails the checker's test (above).
- The implementer's own reception test (`test/test_blind_usb_pd.py`) requests reception on every
  frame, which is why it did not see the defect.

### Documentation gaps the implementer listed (NOTES.md, condensed)

1. **Event timing is not in ISA.md** (`EVTOUT` at c visible at c+1 only; `WAITEVT` mode 0 passes
   only if stalled in that cycle; a 1-cycle pulse is missed by the instruction after the
   `WAITEVT`; a lane sees its own events, the bus is the OR of all four). Found in
   `ISA.lean`/`System.lean`.
2. **No multi-lane program format**; the assembler and `.pasm` are one lane each and
   `blind_<name>.pasm` suggests one file; this protocol needs four.
3. **`cfg_mode` releases the bidirectional pads** (`uio_oe` forced to 0) and pauses all lanes;
   ISA.md says only the latter. A status readback kills a frame on `uio` and pauses a receiver.
   No way to read status while lanes run.
4. **`HOST_TX` is one register**, no queue; one byte per readback.
5. **Input crossbar numbering is implicit** (logical k = lane k/4 pin k%4; physical 0-7 `ui_in`,
   8-15 `uio_in`).
6. **Lane 1's default inputs are `ui_in[7:4]`, the host SPI pins**, which toggle during live
   streaming; nothing warns about it.
7. **Shared codec arbitration**: "lowest lane index wins", but the losing lane's command fate is
   not documented. (This trial's defect is the other side of it: lane 0 wins over lane 3.)
8. **`SHLC`/`SHRC` wording** reads as shifting in the new carry; Lean rotates through the old.
9. **`CODEC_CRC_RAW`**: carry is the *new* `crc[0]`; the CRC register is the raw reflected
   remainder (no final complement), residue `DEBB20E3`; only in `Codec.lean`.
10. **`HOST_RX` on an empty FIFO** (value written to `rd`) and push to a full FIFO are unspecified.
11. **The harness silently drops lockstep** when `plumb-golden` is missing, and `make test` does
    not build it.
12. **`test/Makefile` defaults to Icarus**; `make -C test` alone is not the Verilator run.
13. No `WAITPIN` with timeout, no "jump if carry clear": both cost words at 64 per lane.

## Checker's notes (CHECKER_NOTES.md, condensed)

- **Transmit**: the full BMC transmit role for SOP messages; every INTERFACE.md timing is inside
  the spec (tStartDrive 0.56 us before the first edge, tHoldLowBMC 2.08 us, tEndDriveBMC at most
  5.36 us, high hold exactly 1 UI). Stated, legitimate limits: SOP only (no SOP'/SOP'', Hard or
  Cable Reset, BIST carrier); tInterFrameGap and the line-idle check left to the host;
  Rp-based collision avoidance is analog; bytes 3 onward must be streamed live in a ~100 us
  window per byte, and a late byte stretches a bit and sends an invalid frame with no abort; N <=
  123 bytes.
- **GoodCRC reception**, a real subset:
  - CRC-32, length (2 bytes) and EOP are checked on chip; MessageID and Port Power Role go to the
    host through header bits 11..8. That split is fine.
  - **The message type is not checked on chip and cannot be checked by the host** (only bits
    11..8 are reported): any 2-byte control message with the right MessageID is taken as a
    GoodCRC. The checker calls this the one real weakness, fixable by reporting the low header
    byte too.
  - **SOP detection is weaker than the spec**: only the last 2 bits of Sync-1 and all of Sync-2
    are matched. A reply with K-codes 1 and 2 corrupted is accepted (the spec rejects it); one
    with only Sync-2 corrupted is rejected (the spec accepts 3 of 4). The Preamble is not
    checked, which the spec allows.
  - **Invalid 5b codes are not rejected by themselves**, only through the CRC; an invalid code
    that decodes to the right nibble passes.
  - Bit-rate tolerance (about 125..225 cycles) is wider than the spec's 151.5..185: fine for a
    receiver. Wait 51,200 cycles (1.024 ms), inside tReceive. Retries and Hard Reset fallback are
    the host's.
  - **The chip cannot receive a Request** (or any message longer than 2 bytes), so it cannot
    answer one with a GoodCRC within tTransmit: it can advertise capabilities and see them
    acknowledged, but cannot complete a contract. The most important limit of the subset;
    INTERFACE.md does not claim more.
- Ambiguities and the checker's choices: level before the first edge taken as low, tStartDrive
  -1..+1 us; duty cycle of a 1 bounded at half the UI range (Plumb is exactly 83/83); per-bit
  limits allow 1 cycle of quantisation, the frame average none; the high hold after the trailing
  edge accepted at 1 UI +-1; tEndDriveBMC measured from the trailing edge; INTERFACE.md's t0
  checked with +-1 slack; "330 kbit/s" replies are 151.6 cycles/bit (330 exactly is not on the
  20 ns grid); the 0xFE "waiting" status cannot be observed (reading needs `cfg_mode`); header and
  Source_Capabilities content rules check host-built bytes.
- Self-tests (rerun by the judge, both pass): sink vs the checker's reference transmitter, 228
  spec-correct frames clean, 33 injected faults each caught under its own rule, 192 reply variants
  as intended; host flow vs a fake chip, 12 TX frames + 12 reply cases clean, 3 fake-chip faults
  caught. The fake chip keeps INTERFACE.md's promise that unrequested frames leave the receiver
  idle, which the real firmware does not.

## Judge's notes

- Files added by the judge: this file, `judge_sigrok_pd.py`, and the diagnostic
  `judge_diag/test_judge_pd_diag.py`. No harness or integration fix; nothing of the implementer's
  or the checker's was changed.
- The failure is the firmware's, not the checker's: the checker's first reception-test frame
  follows INTERFACE.md (all four lanes enabled as its setup says, no reception requested for that
  frame, which INTERFACE.md says is allowed and changes nothing). The Lean model agrees with the
  RTL on every cycle, so this is a program defect, not a chip one.
- Build products (`build/`, `test/sim_build*`) and the full logs are not committed; the commands
  above regenerate them.
