# Blind trial checker: USB Power Delivery (sink side)

Plumb plays a USB PD source and sends BMC frames on CC (`uio[0]`). This folder is the sink at
the far end. It was written from the USB PD specification (chapter 5, physical layer) and the
implementer's `INTERFACE.md`, without seeing the implementer's firmware, notes or tests.

| File | What it is |
| --- | --- |
| `pd_spec.py` | Spec constants: timing limits in 20 ns cycles, 4b5b table, K-codes and ordered sets, the bit-serial CRC-32, header and PDO layout |
| `pd_sink.py` | The sink model. `analyze()` recovers BMC from the per-cycle CC samples and checks the transmit rules, reporting each violation with its cycle. `goodcrc_reply()` builds the sink's answer: a good GoodCRC or a broken one |
| `ref_bmc_tx.py` | Pure-Python reference BMC transmitter, written from the spec. Its knobs break one rule at a time. |
| `pd_host.py` | Host and far-end driver: the INTERFACE.md host protocol, live streaming inside the documented window, reply timing, status reads, and the scenario lists |
| `test_blind_usb_pd_checker.py` | The cocotb test: RTL on Verilator in lockstep with the Lean model |
| `selftest_pd_sink.py` | Self-test: the sink against the reference transmitter |
| `selftest_host_flow.py` | Dry run of the host flow against a fake chip that keeps INTERFACE.md's promises, plus three fake-chip faults the checker must catch |
| `CHECKER_NOTES.md` | Rules checked, whether the INTERFACE.md subset is legitimate, ambiguities |

## Run the cocotb test

The implementer's programs are not on this branch. Copy them in, then run from the repository
root:

```sh
# 1. the four programs INTERFACE.md names (lane 0's is needed for the reception test)
cp <implementer checkout>/firmware/programs/blind_usb_power_delivery{,_sop,_phy,_rx}.pasm firmware/programs/

# 2. the Lean golden model for the lockstep (the test refuses to run without it)
nix develop -c lake build plumb-golden

# 3. the checker's test on Verilator, in lockstep with Lean
PYTHONPATH=$PWD/docs/blind-trial/checkers/usb_power_delivery \
  nix develop -c make -C test SIM=verilator COCOTB_TEST_MODULES=test_blind_usb_pd_checker
```

Pass `COCOTB_TEST_FILTER=test_pd_source_messages` or `test_pd_goodcrc_reception` to run one
test. For the gate-level run, add `GATES=yes` (with the routed netlist in
`test/gate_level_netlist.v`). For the sigrok pass criterion, set `PLUMB_CAPTURE_DIR`: the
harness's `pin_capture` then writes a VCD of the pins for each test.

There are two tests:

- `test_pd_source_messages` (lanes 1-3). It sends 12 frames: Source_Capabilities with 1, 2, ...,
  7 PDOs (6 to 30 bytes, so up to 27 bytes are streamed live), then Accept, PS_RDY, Reject,
  Soft_Reset and Get_Sink_Cap. MessageID counts 0..7 and wraps.
- `test_pd_goodcrc_reception` (lanes 0-3). It sends one frame without a reception request,
  then 12 reply cases: a good GoodCRC at 300, ~330 and 270 kbit/s and at a fractional bit time;
  a corrupted CRC; an invalid 5b code; a reply cut off before EOP; a 6-byte reply; a wrong
  MessageID; Port Power Role 1; no reply; and an Accept instead of a GoodCRC.

On every frame the test checks:

- the sink model's spec rules, with no violation allowed;
- that the decoded message equals the bytes pushed;
- INTERFACE.md's timing claims;
- that only `uio[0]` is used;
- the lane 2 frame count;
- for reception, lane 0's status and the host's MessageID and role comparison.

## Run the self-tests (no simulator, no firmware)

```sh
cd docs/blind-trial/checkers/usb_power_delivery
python3 selftest_pd_sink.py      # sink vs the reference transmitter
python3 selftest_host_flow.py    # host flow vs a fake chip, plus 3 fake-chip faults
```

Both also run under `pytest`.
