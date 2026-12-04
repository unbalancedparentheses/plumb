# LPC checker notes (blind trial)

The checker for `lpc`. Written without seeing the implementer's firmware, notes, branch or PR, or
any sigrok decoder. Inputs: the Intel *Low Pin Count Interface Specification* rev. 1.1
(251289-001, August 2002; the copy mirrored on archive.org from Intel's download centre), the
implementer's `INTERFACE.md`, and Plumb's general docs and test harness on `main`.

## Files

| File | What it is |
| --- | --- |
| `lpc_peripheral.py` | The far end: an LPC peripheral with I/O and memory registers, configurable wait SYNCs, error SYNC, no response and reserved SYNC, and a checker of every rule below. Pure Python, one call per chip cycle, so cocotb and the self-tests drive it the same way. Also the scoreboard and the random request and plan generators. |
| `test_blind_lpc_checker.py` | The cocotb test: loads `blind_lpc.pasm` (lane 2) and `blind_lpc_clk.pasm` (lane 3) from `firmware/programs/` at run time, runs LPC cycles through the host commands of INTERFACE.md, checks the reported status and data. Lean lockstep through `LockstepHarness` from `test/test_plumb.py`. |
| `lpc_ref_host.py` | A small LPC host from the spec, for self-testing only. It can inject one fault at a time. |
| `selftest_lpc_model.py` | Model against the reference host: clean traffic, then 20 injected faults. |
| `selftest_bench.py` | The cocotb test's own flow (`run_list`) against a fake chip that decodes the host SPI commands and behaves as INTERFACE.md describes, with the reference host on the wire, plus three negative controls. |
| `Makefile` | `selftest`, `test`, `test-gl`, `test-gate`. |

## Running it

Once the implementer's programs exist:

```sh
cp <implementer checkout>/firmware/programs/blind_lpc.pasm \
   <implementer checkout>/firmware/programs/blind_lpc_clk.pasm firmware/programs/
nix develop -c lake build plumb-golden                  # Lean lockstep; without it the test runs RTL only
nix develop -c make -C docs/blind-trial/checkers/lpc test      # RTL, Verilator, lockstep
nix develop -c make -C docs/blind-trial/checkers/lpc test-gl   # routed netlist (GATES=yes, PDK_ROOT)
nix develop -c make -C docs/blind-trial/checkers/lpc selftest  # no chip needed
```

`LPC_SEED` (default 2026) and `LPC_RANDOM` (default 48) set the seed and the number of random
cycles. `PLUMB_CAPTURE_DIR=<dir>` writes the pin capture for the sigrok step, as in the main
suite. The capture's `uio<k>` is the pad level, because the test feeds the resolved pad level
(chip, target and pull resistors) back on `uio_in`.

Two cocotb tests:

- `test_lpc_directed`, 21 cycles: I/O addresses 0x0000 and 0xFFFF, memory 0x00000000 and
  0xFFFFFFFF, data 0x00, 0xFF, 0xA5, 0x5A; a write read back; 8 short waits; 20 and 25 long
  waits; error SYNC on a read (data must still arrive) and on a write; no response on I/O and
  memory reads and writes; reserved SYNC 0011 and 1100 (after 2 waits); a normal cycle after the
  aborts; target reaction delays 1 to 5 chip cycles.
- `test_lpc_random`, 48 cycles: random kind, direction, 16- or 32-bit address (half of them
  reused, so reads see earlier writes), data; random plan: about 60 % no wait, 1-8 short waits,
  1-20 long waits, 15 % error SYNC, 8 % no response, 5 % reserved SYNC; delay 1-5.

Expected results (scoreboard, against a shadow copy of the registers):

| Target plan | Lane 2 status | Lane 3 data | Peripheral's view |
| --- | --- | --- | --- |
| ready | `0x08` | read: the register | write stored |
| error SYNC | `0x0A` | read: the register (4.2.1.10: data is still transferred) | write **not** stored (this target's policy) |
| no response | `0x0C` | `0x0F` | cycle aborted |
| reserved SYNC `r` | `0x0C` | `r` | cycle aborted |

Also checked: the peripheral decoded exactly one cycle with the requested type, direction,
address and write data, and the idle bus after start (LCLK low, LFRAME# and LRESET# high, LAD
driven 1111, `uio_oe[7]` = 0). Any protocol violation fails the test with its chip cycle (the
harness's cycle count, the same as a lockstep divergence message) and LPC clock number.

### How the test drives the host

Per cycle: in cfg mode push the first 4 bytes, leave cfg mode; if the request is longer (memory
read 5 bytes, memory write 6), run until LCLK has not risen for 60 cycles (lane 2 is waiting
for a byte), then push the rest. Run until the peripheral has seen the cycle end (target TAR
clock 2, or the clock after an abort), 30 more cycles, then read lane 2 (repeat every 50 cycles
while it is `0x00`) and lane 3.

cfg mode is entered only in the cycle right after an LCLK falling edge, or after LCLK has been
still for 40 cycles. This keeps to INTERFACE.md's rule (enter only while LCLK is low) with
margin: the next rising edge is several lane cycles away when the lanes resume.

### Pad model and timing reference

`uio_in` on step `k` is the pad level after step `k-1`: chip output where `uio_oe` = 1,
otherwise the target's drive, otherwise the pull (LAD, LFRAME#, LRESET# up; LCLK down;
`uio[7]` 0). A rising edge is the step whose output first shows LCLK = 1. The peripheral
samples LAD and LFRAME# on that step. Its next nibble appears on `uio_in` `delay` steps later.
`delay` = 1 is the realistic one: PCI Tval is at most 11 ns, under one 20 ns chip cycle.
INTERFACE.md allows up to 5.

## Rules checked

`[spec]` rules are always on. `[iface]` rules are what INTERFACE.md declares for this host
(subset and timing); they are on by default and can be turned off (`strict_interface=False`).

| # | Rule | Source | Class |
| --- | --- | --- | --- |
| 1 | START is the LAD value on the **last** clock LFRAME# is low; 0000 starts a target cycle, 1111 is stop; 0001, 0100-1100 are reserved (cycle ignored until the next LFRAME#) | 4.2.1.1, 4.2.1.12 | spec |
| 2 | START values 0010/0011 (bus master grant) and 1101/1110 (firmware memory) are outside the declared subset | INTERFACE "Not covered" | iface |
| 3 | LFRAME# low exactly 1 clock at START (the spec allows more; see ambiguities) | INTERFACE | iface |
| 4 | START and CYCTYPE+DIR are driven by the host (all four LAD enables on) | 4.2.1.1, 4.2.1.2 | spec |
| 5 | CYCTYPE+DIR: bits 3:2 = 00 I/O or 01 memory, bit 1 = direction, **bit 0 driven 0 by the host**; 11 is reserved | 4.2.1.2 | spec |
| 6 | CYCTYPE 10 (DMA) is outside the declared subset | INTERFACE | iface |
| 7 | ADDR: 4 nibbles (I/O) or 8 (memory), **most significant nibble first**, driven by the host | 4.2.1.5, 5.1, 5.2 | spec (decoded address compared with the request) |
| 8 | Write DATA: 2 nibbles, **least significant first** | 4.2.1.7 | spec (decoded byte compared with the request) |
| 9 | Read DATA: the host assembles the target's 2 nibbles LSN first | 4.2.1.7 | spec (lane 3 byte compared with the register) |
| 10 | Host TAR: clock 1 driven 1111; clock 2 tri-stated (all LAD enables off) and reading 1111 | 4.2.1.4, 10.1 | spec |
| 11 | No contention: on no chip cycle does the host enable a LAD driver while the target drives LAD; the host drives nothing during SYNC, read DATA and the target's TAR | 4.2.1.4 | spec |
| 12 | Target TAR: 1111 then floating 1111, then the host may drive again | 4.2.1.4 | spec (target side, self-check) |
| 13 | SYNC: 0000 ready, 0101 short wait, 0110 long wait, 1010 error; anything else (including 1001 Ready More, DMA only, and 1111 = nobody) is undefined on a target cycle | 4.2.1.8 | spec |
| 14 | After error SYNC on a read the data byte is still transferred (host reports `0x0A` with the data) | 4.2.1.10 | spec (scoreboard) |
| 15 | Host abort only when the 3rd undefined SYNC clock of the SYNC phase has been sampled; never during waits or other phases; and an abort by then at the latest (one violation at the 4th) | INTERFACE (the spec allows more; see ambiguities) | iface |
| 16 | A host that never aborts a dead cycle (64 undefined SYNC clocks) | 4.2.1.9 | spec |
| 17 | Abort: LFRAME# low for **at least 4** consecutive clocks; LAD **driven** 1111 by the 4th; the last value while LFRAME# is low is 1111 (stop), so LFRAME# is high for a clock before anything new | 4.2.1.13 | spec |
| 18 | Abort shape: exactly 4 LFRAME#-low clocks, LAD released on 1-3, driven 1111 on 4; then a clock with LFRAME# high and LAD driven 1111 | INTERFACE | iface |
| 19 | An aborted cycle transfers nothing: an aborted write is not stored | 4.2.1.13 | spec (scoreboard) |
| 20 | Setup: LAD and LFRAME# do not change in the rising-edge cycle itself (PCI Tsu = 7 ns; at 20 ns resolution a change in that cycle is a setup of 0) | 10.1 to PCI 2.3 4.2.3 | spec |
| 21 | Setup of host-driven levels at least 2 cycles | INTERFACE "Wire timing" | iface |
| 22 | LCLK period at least 2 cycles (30 ns, 33 MHz maximum) | PCI 2.3 | spec |
| 23 | LCLK high exactly 1 chip cycle; rise to rise at least 6 cycles | INTERFACE | iface |
| 24 | LRESET# never asserted (if it is, the peripheral resets and tri-states, as in 9) | INTERFACE, ch. 9 | iface |
| 25 | `uio[7]` never driven | INTERFACE | iface |
| 26 | Peripheral stops driving LAD on the clock after it samples LFRAME# low | 4.2.1.11 | target side (self-check) |
| 27 | Peripheral uses one wait type per cycle | 4.2.1.8 | target side (self-check) |

Hold time is not checked separately. PCI Th = 0, and the model samples in the rising-edge cycle,
so any change one cycle later already has 20 ns of hold.

## The declared subset

INTERFACE.md declares: host-initiated target I/O read/write (16-bit address) and memory
read/write (32-bit address), 1 byte each; SYNC ready / short / long / error; both turn-arounds;
abort on no response or a reserved SYNC. It leaves out DMA, bus master, firmware memory cycles,
LDRQ#, SERIRQ, CLKRUN#, LPCPD#, LRESET# assertion and a free-running 33 MHz LCLK.

**Is it a legitimate subset?** Yes as a subset of *cycle types*, with two caveats.

- **Cycles.** Table 3 makes memory read/write optional for hosts, bus master and firmware
  memory optional for hosts, and I/O read/write and DMA "optional for peripherals". Read with
  "Hosts and peripherals shall implement the cycle types as described in Table 3", that makes
  I/O and DMA mandatory for a host. So a full spec host must do DMA, and this one is a
  **subset**, not a compliant host. What it does implement follows the spec's field order,
  encodings, turn-arounds, SYNC handling and abort. The sideband signals it leaves out are
  optional in Table 2.
- **Clock.** LPC says LCLK is "the same 33 MHz clock as PCI" (Table 1). Here it is a gated pulse
  train (at most 8.3 MHz, stopped low between cycles and while the host waits for bytes). PCI 2.3
  allows any frequency from DC to 33 MHz and stopping the clock low. Chapter 9 says the clock is
  "assumed to be running" when LRESET# deasserts, and a real peripheral with internal logic on
  LCLK (a Super I/O, a TPM, a PLL-clocked part) may not tolerate a gated clock. For a
  synchronous behavioural peripheral like this model it makes no difference. It is a real limit
  for hardware, and the result should state it.
- LRESET# held high is fine on a bench but not a system reset (chapter 9).

## Ambiguities and choices

1. **Abort threshold.** 4.2.1.9 says the host *can* abort after 3 *consecutive* clocks without a
   defined SYNC, and after more than 8 short waits it *may* abort. Table 5 says a host that sees a
   reserved SYNC "is allowed to abort". INTERFACE.md counts the 3rd undefined clock in the SYNC
   phase, not necessarily consecutive, and never times out waits. Both are within the spec: the
   host may abort on any reserved value and is never required to time out. The checker holds the
   host to what INTERFACE.md declares. This target never mixes waits and undefined values except
   in one plan (waits, then reserved), so consecutive and cumulative counts agree.
2. **Extended START.** The spec lets the host hold LFRAME# low for several clocks and change
   START; the peripheral uses the last value. The model implements that (the self-test checks a
   2-clock START is accepted with spec-only checks). Holding the host to exactly 1 clock is an
   `[iface]` check only.
3. **What "driving 1111 by the 4th clock" means in an abort.** Released LAD reads 1111 through
   the pull-ups, so the pad level alone would pass. The checker requires the host to *drive* 1111
   (enables on) on one of the first 4 low clocks, as 4.2.1.13 says "drive", and the last low clock
   to read 1111.
4. **Tval at a slow clock.** PCI's Tval (2-11 ns after the rising edge) is written for a 33 MHz
   clock. The checker requires only setup before the next edge, not output valid within 11 ns of
   the previous one. INTERFACE.md changes host outputs some cycles after the edge. That is
   harmless for a synchronous peripheral but not literally Tval.
5. **Error SYNC on a write.** The spec says the data "had already been transferred". Whether a
   target keeps it is up to the target. This one discards it. The directed test reads the address
   back, so this policy is visible but is not a claim about the host.
6. **Spec typos.** Table 7 ("Host Initiated Memory Write") lists TAR 5 and SYNC 2 clocks, which
   means SYNC 5 / TAR 2 or a typo; the "Memory Read" column headers in Tables 7, 9 and 10 are
   copy-paste errors. Figure 2 gives the field order unambiguously. I/O cycles "minimum number of
   wait-states between bytes is 1" (5.2) applies to multi-byte transfers, which do not exist here.
7. **1001 (Ready More) on a target cycle** is not allowed (4.2.1.8). The model treats it as
   undefined, as INTERFACE.md does.
8. **Idle bus.** The spec does not say whether the host drives LAD between cycles. INTERFACE.md
   says it does (1111); the test checks that once after start, and the contention check covers
   it from then on.
9. **INTERFACE timing indexing.** "First present 1 to 6 cycles after the rise cycle" is read as:
   the value on `uio_in` of step rise+1 ... rise+6. The model uses 1-5.

## Self-test results (this commit)

`make selftest` (model and flow; no chip):

- Clean traffic, seeds 1-3: 300 cycles each (about 225 ready, 40 error SYNC, 35 aborts per seed,
  about 5,600 LPC clocks and 65,000 chip cycles), **0 violations, 0 result errors**; spec-only
  mode: 0.
- 20 injected host faults, each caught by the check it targets: CYCTYPE bit 0 set, DMA
  CYCTYPE, reserved START, address LSN first, write data MSN first, read data assembled MSN
  first, TAR clock 1 not 1111, TAR clock 2 driven, host driving during SYNC (contention),
  LFRAME# pulse mid-address, 2-clock abort, abort without driving 1111, abort ending in a new
  START, abort after 1 undefined SYNC, abort during waits, no abort, LAD changing in the
  rising-edge cycle, LCLK high 2 cycles, LRESET# pulse, 2-clock START (iface only; accepted by
  the spec checks).
- Test flow against the fake chip: directed (21 cycles) and random (48) pass. The three negative
  controls (read nibbles swapped, TAR 2 driven, address LSN first) fail the test as they should.

The cocotb test itself has not run against real firmware: the programs are not on this branch.
Without them it stops at once with "implementer firmware missing". To check the harness side I
ran it on Verilator with Lean lockstep on, using two throwaway idle programs (not committed):
lane 2 drives LAD = 1111, lane 3 holds LCLK low and LFRAME# and LRESET# high. Loading, the input
crossbar, the lane enable, cfg-mode entries, readbacks and the idle-bus check all passed, with no
lockstep divergence and no protocol violation. The test then failed as it should, with "the
cycle did not finish on the wire".
