# Plumb: a programmable protocol emulator with a machine-checked RTL

*Write-up for the Jane Street Protocol Emulator ASIC Competition.*
*Target: IHP 130nm CMOS5L (`ihp-sg13cmos5l`) through Tiny Tapeout, 8×4 tiles.*
*Team: LambdaClass and collaborators, Buenos Aires.*

## 1. Summary

Plumb is a small chip that speaks wire protocols it was not designed for. It has four
independent lanes. Each lane is a tiny processor whose instructions all take exactly one clock
cycle, so a program's timing on the wire can be read off its instruction stream. The lanes share a
CRC/line-coding unit, reach any pin through crossbars, and can signal each other on the next
cycle. A host loads programs over SPI after reset. UART, SPI, I2C, low-speed USB, Ethernet
framing, CAN, 1-Wire and WS2812B all run as software on the same silicon, and so do 48 more
protocols in the census ([`CENSUS.md`](./CENSUS.md)).

The RTL is not written in Verilog. It is written in [LambdaHDL](https://github.com/unbalancedparentheses/lambda-hdl),
a hardware description language embedded in Lean 4, next to an executable Lean model of the ISA.
That lets us prove in Lean that each hardware block computes the same function as the ISA
model, and then check the emitted Verilog and the gate netlist against each other with
conventional tools.

Status, stated plainly:

- **Proved in Lean** (no `sorry`; every theorem except two universal CRC residue properties is kernel-checked from Lean's three standard axioms only, see *Trusted base* in §4.1): the whole `PlumbCore` RTL matches the
  chip model on every cycle, from reset, for any inputs; each block refines the ISA model;
  properties of the CRC and line codecs; safety properties of the top level; and cycle-exact
  waveforms for the shipped UART, SPI, I2C and WS2812B programs. For UART TX the proof reaches
  the RTL's output pin: the shipped program on `PlumbCore` drives the exact UART waveform on
  `uo_out[0]`. Section 4.1 gives the exact scope, including what is *not* proved.
- **Checked by tools:** Verilog ≡ gate netlist (Yosys SAT), 21 unbounded safety properties
  (SymbiYosys PDR), DRC/LVS/precheck on the routed layout, and Tiny Tapeout's own GitHub
  flow (GDS, precheck, gate-level test).
- **Tested:** every protocol, in lockstep with the Lean model, on RTL, on the synthesized
  netlist and on the routed post-layout netlist.
- **Not yet done:** nothing has run on real hardware. Bring-up on a Tang Nano 20K FPGA is
  planned (Section 7).

## 2. Architecture

```text
                    RP2350 host on the Tiny Tapeout demo board
             (32-bit SPI program loader on ui_in[7:5], uo_out readback)
                                      │
                                      ▼
   ┌────────────────────────────────────────────────────────────────────┐
   │                        tt_um_plumb (IHP 130nm)                     │
   │                                                                    │
   │  ┌─────────────┐  ┌─────────────┐  ┌─────────────┐  ┌───────────┐  │
   │  │   Lane 0    │  │   Lane 1    │  │   Lane 2    │  │  Lane 3   │  │
   │  │ 64×16 IMEM  │  │ 64×16 IMEM  │  │ 64×16 IMEM  │  │64×16 IMEM │  │
   │  │ r0..r3, dly │  │ r0..r3, dly │  │ r0..r3, dly │  │r0..r3, dly│  │
   │  └──────┬──────┘  └──────┬──────┘  └──────┬──────┘  └─────┬─────┘  │
   │         └────────────────┴────────┬───────┴───────────────┘        │
   │                                   │                                │
   │        ┌──────────────────────────┼──────────────────────────┐     │
   │        ▼                          ▼                          ▼     │
   │ ┌─────────────────┐    ┌────────────────────┐    ┌───────────────┐ │
   │ │ Shared codec    │    │ 4-channel event    │    │ 16×16 pin     │ │
   │ │ CRC/LFSR, NRZI, │    │ crossbar (1 cycle) │    │ crossbars ×3  │ │
   │ │ bit-stuff, Manch│    │                    │    │ (in, out, OE) │ │
   │ └─────────────────┘    └────────────────────┘    └───────┬───────┘ │
   └──────────────────────────────────────────────────────────┼─────────┘
                                                              ▼
                        24 digital pins (8 in, 8 out, 8 bidirectional)
```

The design choices, and why:

1. **One cycle per instruction, explicit delays.** No pipeline, cache or branch prediction. An
   8-bit delay counter, plus short inline delays on `OUTBIT`/`INBIT`, sets bit timing. Timing
   becomes arithmetic on the program, which is what makes the waveform proofs tractable. The
   ISA has 16 opcodes (`docs/ISA.md`); every one of the 65,536 16-bit words decodes to exactly
   one instruction.
2. **Four lanes with private 64-instruction memories.** Four unrelated protocols can run at once,
   or two lanes can cooperate on one protocol (USB uses one lane to receive and one to transmit).
3. **Pin crossbars.** Any lane's four logical pins can be routed to any physical pin at runtime,
   for input, output and output-enable separately. Two lanes can share a bidirectional pair, which
   USB's half-duplex D+/D− needs.
4. **One shared codec instead of per-lane copies.** Software CRC-32 would not fit the cycle budget
   of a bit loop. The shared unit does a reflected CRC/LFSR step of up to 32 bits, NRZI,
   six-ones bit-stuff detection and Manchester encoding in one cycle. Sharing saves area and
   means there is one block to prove, not four.
5. **Event crossbar.** A lane can wake or signal another lane on the next cycle (`EVTOUT` →
   `WAITEVT`). This is what enables protocol bridges, RX/TX handoff, and cycle-exact
   man-in-the-middle fault injection: one lane decodes traffic and triggers another lane to
   corrupt a specific bit.
6. **Streaming host FIFOs.** With `stream_en` set, the host can push bytes into a 4-deep FIFO
   per lane while all lanes keep running. This is how the Ethernet transmitter sends payloads
   that are not stored in instruction memory.
7. **Reset everything.** ASIC flip-flops power up in unknown states and a deselected Tiny
   Tapeout design loses its state, so every register resets from `rst_n`, and in configuration
   mode the chip drives no bidirectional pins.

### Compared with other approaches

| | Fixed peripherals | Soft-core CPU | RP2040/RP2350 PIO | Plumb |
| :--- | :---: | :---: | :---: | :---: |
| New protocols after tapeout | No | Bit-banged, with jitter | Yes (32 shared instructions) | Yes (4 × 64 private instructions) |
| Cycle-exact timing | Fixed | No | Yes | Yes |
| Hardware CRC / NRZI / bit-stuff / Manchester | Per block | No | No | One shared unit |
| Pin routing | Fixed pinmux | Fixed GPIO | Contiguous pin windows | Full crossbar |
| Lane-to-lane signalling | No | Interrupt latency | 8 IRQ flags | 4-channel, next cycle |
| Load-time program check | No | No | No | Per lane, proved sound |

**Compared with an on-chip certificate kernel.** MarcosAsh's design has an on-chip certificate
kernel that rejects uncertified firmware. Plumb's checker is different in kind, and weaker in
what it checks: it checks one fixed, simple property with no certificate from the host, so it
cannot express timing, protocol or information-flow properties that a certificate could carry. What
Plumb adds is the link between the gates and the property: the hardware is emitted from an
expression proved equal to `checkProgram`, the RTL register is tied to the spec through the
whole-chip refinement, and `checkProgram` is proved sound for every execution, all in the Lean
kernel. We have not compared areas or proofs with that design in detail.

## 3. Protocols

Every protocol below is a program loaded over SPI. There is no UART, SPI, I2C or USB hardware
block on the chip. "Proved" means a Lean theorem about the waveform (Section 4.1); "tested"
means lockstep simulation against the Lean model plus an independent decoder (Section 4.3).

| Protocol | Lanes | Instructions | Evidence |
| --- | --- | --: | --- |
| UART TX / RX (8N1) | 1 each | 14 / 8 | Tested; a smaller variant is proved |
| SPI master, mode 0, full duplex | 1 | 16 | Tested; a smaller variant is proved |
| I2C master, open drain, 100 kHz (400 kHz by changing two words) | 1 | 35 | Proved for every SCL rate; tested at both |
| WS2812B LEDs, datasheet timing, frames of any length | 1 | 27 | Proved; tested |
| Low-speed USB 1.1 HID keyboard (stretch goal) | 2 (RX + TX) | 37 + 64 | Tested; codec steps proved |
| Ethernet TX at the 10BASE-T line rate (10 Mbit/s) through the hardware serializer | 1 | 39 | Whole frame proved end to end on the RTL's pins for the shipped feeder (its `HOST_TX` cadence by the verified timing checker; preamble, SFD, data, CRC-32 FCS, TP_IDL); tested (decoded from pin edges, FCS checked, opens in Wireshark) |
| Ethernet frames, Manchester at 1 Mbit/s in lane firmware, payload streamed from host | 2 (TX + FCS) | 52 + 49 | Tested; CRC-32 residue proved |
| Manchester Ethernet RX at 1 Mbit/s with CRC check, bridged to another lane | 2 | 44 + 10 | Tested |
| CAN 2.0A, open drain, 500 kbit/s, bit-stuffing, ACK slot read back | 1 | 61 | Tested |
| Dallas 1-Wire master, standard speed | 1 | 38 | Tested |
| Man-in-the-middle fault injection | 3 | 8 + 10 + 16 | Tested; event timing proved on a minimal program |
| Manchester loopback | 2 | 34 + 8 | Tested |
| UART + WS2812B + I2C + SPI at once | 4 | 14–31 each | Tested |

Notes on the two stretch goals:

- **USB.** The firmware handles `SETUP → DATA0 → ACK` and `IN → DATA1`, sending a full 8-byte
  HID boot keyboard report with hardware CRC-16, NRZI and bit-stuffing, against a simulated USB
  host. It has not yet enumerated on a real PC. Its bit period was 24 cycles, which is
  1.5 Mbit/s only at a 36 MHz clock; it is now 33 cycles (1.515 Mbit/s at 50 MHz, within USB's
  ±1.5%), and the simulated host checks every transition lands on the bit grid. Real enumeration also needs descriptors and addressing, which will come from the host.
- **Ethernet: 10BASE-T line rate through a hardware serializer.** 10BASE-T needs 50 ns
  half-bits, 2.5 cycles at 50 MHz, which a one-instruction-per-cycle bit loop cannot reach. A
  small serializer (`PlumbEthTxStep`, SPI command `0x9`, 83 flip-flops, 0.8% of the tile) takes
  bytes from a lane's ordinary `HOST_TX`, adds preamble and SFD, Manchester-codes at half-bits of
  3 and 2 cycles (exactly 100 ns per bit at 50 MHz; bit-boundary edges 10 ns early, mid-bit edges
  exactly periodic), appends the CRC-32 FCS, TP_IDL and the inter-frame gap, and drives one
  lane's TX+/TX- while the frame is on the wire. `eth_10m_serializer_tx.pasm` feeds it one byte
  every 40 cycles; `test_20` decodes the frame from the pin edges with an independent decoder,
  checks the FCS and every bit period, and the frame opens in Wireshark with a good FCS. The
  host SPI stream (one byte per 64 cycles at most) cannot keep up with 10 Mbit/s, so line-rate
  payloads come from lane programs. Receive stays at 1 Mbit/s in lane firmware. The older
  firmware-only transmitter (Ethernet II + IPv4 + UDP, payload streamed by the host,
  [`plumb_10baset_stream_janestreet.pcap`](./captures/plumb_10baset_stream_janestreet.pcap))
  still runs at 1 Mbit/s. Earlier versions of this repository described that transmitter as
  10 Mbit/s; that was wrong by a factor of ten.

Protocol census. [`CENSUS.md`](./CENSUS.md) lists 48 further protocols, each a separate program
in `firmware/programs/` (71 programs in all, every one within 64 words), run at real-world timing
at 50 MHz: serial (DMX512, MIDI, LIN, Modbus RTU, S.BUS), synchronous (Microwire, MDIO, JTAG,
cJTAG, 3-wire SPI, AVR PDI, SD CMD line, ST7735, TLC5620, NES pad, Game Boy link, SLE 4442,
Maple bus), audio (I2S, TDM, S/PDIF), automotive (CAN FD, FlexRay, SAE J1850 VPW, SENT), single
wire (PS/2, AM2302, SDQ, HDQ, SWIM, Wiegand), infrared and RF (NEC, RC-5, RC-6, SIRC, PT2262,
Oregon v3, EM4100, T5577, EM4305, ISO 14443A Miller, Qi) and others. Each has a cocotb test in
Lean lockstep against an independent model of the far end that checks the values and the
specification's timing limits (`make census`); 46 also have a sigrok check with a negative control.
None of these programs is proved. The census also states where we fall short: I2S, TDM and S/PDIF
run 1.2 to 1.7 % off the nominal sample rates (50 MHz has no integer divider for them), several
programs leave CRCs or checksums to the host (CAN FD, FlexRay, J1850, SENT), some limits were
taken from memory rather than a datasheet, and USB full speed, 100BASE-TX, FireWire, LFAST, AC'97
and AUD do not fit, with the reason for each.

Real-world timing. The I2C, WS2812B, CAN and 1-Wire programs run at the rates real devices
expect at the 50 MHz design clock, and sigrok's own decoders read them from the test captures
([`SIGROK.md`](./SIGROK.md)):

- **WS2812B:** 62 cycles per bit (1.24 µs), high 0.40 µs for a 0 and 0.80 µs for a 1, low
  0.84 / 0.44 µs, all within the datasheet's ±150 ns; 24-bit GRB words, any number of LEDs
  (the host streams the bytes), and a 301 µs low after the frame, above the 280 µs reset time of
  current parts (older parts need 50 µs).
- **I2C:** 100 kHz by default (SCL low 5.1 µs, high 4.9 µs, tHD;STA = tSU;STO = 4.9 µs, bus free
  time 4.86 µs). The SCL rate is two words of the program; `LDI r2, 60` / `LDI r3, 43` give
  400 kHz. The proofs cover every value of those words. SCL is not read back, so slaves that
  stretch the clock are not supported.
- **CAN:** 500 kbit/s (100 cycles per bit), the most common CAN rate, which every transceiver
  supports, works on longer buses than 1 Mbit/s, and leaves the host time to stream the bytes. The
  host gives the length in bits of SOF..CRC, so stuffing stops after the CRC; the firmware then
  sends the CRC delimiter, a recessive ACK slot (a receiver pulls it dominant), the ACK delimiter,
  7 recessive EOF bits and the intermission, and reports whether the frame was acknowledged.
  It does not arbitrate or send error frames.
- **1-Wire:** standard speed: 500 µs reset, presence sampled at 70 µs, 70 µs slots, write-1 low
  6 µs, write-0 low 64 µs, read sampled at 13 µs.

Waveforms below are rendered from simulation.

![Ethernet frame, Manchester at 1 Mbit/s, payload streamed from the host](./waveforms/eth_10baset_stream.svg)

![CAN 2.0A frame with bit-stuffing and CRC-15](./waveforms/can_20_tx.svg)

![Low-speed USB transmit with bit-stuffing and CRC-16](./waveforms/usb_ls_hid.svg)

![Four protocols on four lanes at once](./waveforms/multilane_4proto.svg)

![Man-in-the-middle fault injection via the event crossbar](./waveforms/mitm_fault_inject.svg)

## 4. Verification

The chain we are trying to close is: *protocol program → ISA model → RTL → Verilog → gates →
layout*. Each arrow is covered by a different method, and they differ in strength. This section
says which method covers which arrow, and where the gaps are.

### 4.1 What is proved in Lean

All theorems are listed in [`VERIFICATION.md`](./VERIFICATION.md) and printed by
[`AxiomAudit.lean`](../lean/Plumb/Proofs/AxiomAudit.lean), which checks that none depends on
`sorryAx`.

**RTL refines the ISA model, block by block.** For the lane, the codec, both crossbars and the
FIFO, the LambdaHDL expression the Verilog is emitted from computes the same function as the
Lean ISA model, for all states and inputs (`laneStepExpr_eq_spec`, `codecStepExpr_eq_spec`,
`route16Expr_eq_spec`, `eventXbarExpr_eq_spec`, `rxFifoStepExpr_eq_spec`). For the lane and
codec this is lifted to every cycle by induction over time (`plumbLaneMod_eq_spec`,
`plumbCodecMod_eq_spec`). LambdaHDL's optimizer is proved to preserve meaning (`eval_opt`), and
the full design is checked well-formed: no combinational loops, no undefined signals
(`plumbDesign_wf`).

**Top level.** For the `PlumbCore` module that wires the blocks together, we prove properties
rather than full equivalence: the output pins equal the ISA model's outputs given the internal
state (`plumbCore_outputs_eq_spec`); configuration mode never drives bidirectional pins; run mode
cannot change instruction memory, crossbars or lane enables; streaming never stalls a lane;
reset reaches a known state; and the design's runtime assertions can never fire.

**Codec.** For all 2³² CRC states, appending the complemented CRC yields the Ethernet residue
`0xDEBB20E3` (and the USB CRC-16 residue `0xB001` for all 2¹⁶ states). Manchester mode advances
the CRC once per bit, and NRZI decoding inverts encoding. For every codec state with stuffing
enabled, six consecutive 1s raise the stuff request on the sixth bit and not before, and the
stuff bit leaves the CRC unchanged; with stuffing disabled it is never raised.

**Whole chip.** `chip_refines` and `chip_outputs_refine` (`ChipRefinement.lean`): from reset,
for any stream of inputs with `rst_n` high, the `PlumbCore` RTL's state is related to the
whole-chip model `stepChipEth` (`stepChip` plus the 10BASE-T serializer register), and its
`uo_out`, `uio_out` and `uio_oe` equal the model's (`chipOutputsEth`) on every cycle. The
serializer only reads chip state, so `(stepChipEth S ..).chip = stepChip S.chip ..` by
definition. Each RTL output pin carries either the spec chip's pin or, when the serializer owns
its source, the serializer's TX+ / TX- (`rtl_pin_eth`); the lane-isolation and firmware
theorems hold with the serializer enabled, for every pin it cannot take. On the RTL's TX+ pin
every preamble, data and FCS bit is `~b` for `h1` cycles then `b` for `h2` (`rtl_eth_bit_cell`;
5 cycles, 100 ns at 50 MHz with the shipped 3/2). Proving it found no mismatch.

**Shipped firmware.** The programs in `firmware/programs/` are defined in Lean, and
`make verify-asm` checks the `.pasm` files assemble to exactly those words. For every byte
value, with arbitrary inputs on every cycle, the shipped UART TX and RX, SPI, I2C and WS2812B
programs produce exact waveforms on a lane of the ISA model, return to their loop head, and
start up without glitches; UART TX is also proved for any sequence of frames. UART TX, UART RX,
SPI and WS2812B are lifted to the chip model's pins, whatever the other lanes run. For the
Ethernet transmitter, each data bit, the byte handoff and the end of frame are proved at
1 Mbit/s.

**Firmware to the RTL's pins.** `rtl_uartTx_frame` composes the two: with the shipped `uart_tx`
loaded in lane 0 and a byte at the head of its FIFO, bit 0 of the `PlumbCore` design's `uo_out`
port is the UART waveform for that byte on every cycle of the frame. The theorem is about the
LambdaHDL design itself; Verilog emission is covered by the checks in 4.2.

**SWD (a protocol the chip was not designed for).** `swd_host.pasm` (62 of 64 words, lane 2,
SWCLK on `uio[1]`, SWDIO on `uio[0]` with output enable) is an ARM Serial Wire Debug host at
5.56 MHz (9 cycles per bit). The host streams long sequences (line reset, the dormant-to-SWD
selection alert, TARGETSEL) through the FIFO; the lane runs the read transaction. On the ISA
model, `swd_read_frame` proves the full read for every request byte: the request bits on the
wire, SWDIO released before the turnaround clock, the ACK, 32 data bits and parity sampled at
stated cycles, and SWDIO driven high again afterwards; `swd_read_fail` covers any ACK other than
OK, and `swd_boot` shows SWCLK never rises and SWDIO is never driven low at start-up. A cocotb test
connects to a simulated RP2040 (three multidrop debug ports, written from the ADIv5.2 spec) and
reads its `DPIDR`, `0x0BC12477`. Not yet proved at chip level (lane 2's pin routing is tested
only), and not yet run against a real Pico.

**From power-on reset.** `rtl_uartTx_from_reset` (`BootToPins.lean`) removes the starting
assumptions. Start the `PlumbCore` design from reset and feed it exactly the SPI frames the host
loader sends (the `uart_tx` program, a push of byte `b`, a soft reset, lane enable: 1088 cycles),
then any inputs that keep `ui_in[7]` low. For every `t ≤ 85`, bit 0 of `uo_out` at cycle
`1094 + t` is the UART waveform for `b`. `frame_step` proves that one 64-cycle SPI frame applies
its host command for every 32-bit word, symbolically, not by evaluating examples. The same proof
shows that `uo_out[0]` is low for one cycle when the lanes start (`uo_out` has no output enable,
and lane 0's pins reset to 0); a UART receiver on that pin could see it as a start bit.

**Instruction encoding.** `decode` and `encode` are inverse on all 65,536 instruction words.

**How firmware is written.** Lane programs are written in Lean 4, as functions from program
counter to instruction word, or as `.pasm` assembly. Writing them in Lean is what lets the
waveform theorems talk about the exact words loaded into the chip. An experimental front end in
the style of LambdaClass's [Concrete](https://github.com/lambdaclass/concrete)
(`Plumb.Concrete`) compiles four small programs to the same words, but it is a prototype, not
the way firmware is written today.

**What is not proved**, and covered by testing instead:

- **Loading.** Proved from power-on reset only for UART TX; the other programs start from a
  loaded chip. Asserting `rst_n` mid-run is not modelled.
- **Other programs.** USB, CAN, 1-Wire, Manchester and the fault injector have no waveform
  proofs; the 10BASE-T frame is proved on the RTL's pins for the shipped feeder, its
  `HOST_TX` cadence by the verified timing checker (from a loaded, configured chip). Only UART TX is composed all the way to the RTL's
  pins; SPI, UART RX and WS2812B stop at the chip model's pins. I2C is proved on one lane, but
  lane 0's output enables reach no pin (only lanes 2 and 3 drive `uio_oe`), so its open-drain
  lift needs lane 2 or 3.
- **Verilog emission.** LambdaHDL's Verilog backend is not proved correct. Its output is checked
  against the gate netlist by SAT, and against the Lean model by simulation.
- **Trusted base.** Every headline theorem but two depends only on `propext`, `Classical.choice`
  and `Quot.sound`: the whole-chip refinement `chip_refines` / `chip_outputs_refine`, every RTL
  theorem including the boot path from reset (`rtl_load_program`, `rtl_uartTx_from_reset`,
  `rtl_uartTx_boot_line`), the shipped and reference firmware waveforms, the SWD host, and the
  assembler bijection. Their bit-vector steps are kernel-checked (`bv_bits`, `bv_bits_all`,
  `bv_bits_goal` in `Plumb.Proofs.BitLemmas`, named `plumb_bv_bits*` since LambdaHDL ships its own
  `bv_bits`; `bv_omega`, `decide`), not `bv_decide`.
  `make check-sorry` prints how many headline theorems still trust Lean's compiler
  (`Lean.ofReduceBool` via `bv_decide`, or `native_decide`): 2 of 199, the universal USB
  CRC16 and Ethernet CRC-32 residue theorems (`usb_crc16_universal_residue`,
  `eth_crc32_universal_residue`), spec-level properties of the codec, not on the RTL path.
  `plumbDesign_wf` is `rfl`: the kernel runs LambdaHDL's checker on the whole design.
  `AxiomAudit.lean` prints the full
  axiom footprint of each theorem.

**Only checked programs run.** Each lane has a small load-time checker in hardware
(`PlumbVerifier`) that reads the program one word per `0x1` write and keeps a `verified` bit. In
strict mode, the default, a lane can be enabled only if its program is verified, and every write
to its memory disables it. `checkProgram_iff` shows the checker decides `ProgramSafe` (1 to 64
words, no reserved encodings, every jump target inside the program, last word an unconditional
`JMP`), and `safe_pc_in_bounds` shows a lane running such a program keeps its PC inside it and
fetches only legal words, for every input and every number of cycles. Through the extended
`chip_refines`, the RTL checker register equals the spec's (`rtl_checker_matches`), and on the
emitted RTL an enabled lane runs only a checked program while the override is off
(`rtl_runs_only_checked`, `rtl_rejected_lane_idle`). The override (`0xA`) exists for debugging,
lasts until reset, and is reported in every status readback.

### 4.2 What is checked by tools

- **Verilog ≡ gates.** Seven Yosys SAT equivalence checks, combinational and by temporal
  induction, between the LambdaHDL output, the Tiny Tapeout sources in `src/` and the
  synthesized netlists (`test/run_yosys_checks.sh`).
- **Unbounded safety.** SymbiYosys with PDR proves 21 assertions for all time on the Verilog in
  `src/`: configuration mode drives no pins, reset reaches the identity crossbar, no FIFO
  overflows, run mode cannot rewrite configuration, and disabled lanes stay frozen
  (`test/plumb_formal.sby`).
- **Physical sign-off.** The routed layout has 0 DRC, 0 LVS and 0 antenna violations and passes
  all 10 Tiny Tapeout precheck checks (Section 5).

### 4.3 What is tested

- **Protocol census.** 48 more cocotb tests (`make census`), one per census protocol, in the
  same lockstep, each against an independent far-end model ([`CENSUS.md`](./CENSUS.md)).
- **Lockstep simulation.** 28 cocotb tests compare `(uo_out, uio_out, uio_oe)` to the compiled
  Lean model on every cycle, and also check the wire with independent Python models and
  decoders (UART, SPI, an I2C slave that measures the bus timing, WS2812B against the datasheet,
  a 1-Wire slave timed in microseconds, a USB host, an Ethernet frame/FCS checker, a CAN receiver
  that ACKs). They pass on Verilator and Icarus. An earlier 18-test suite also passed on the
  synthesized netlist with randomized flip-flop power-up and on the routed IHP netlist with
  power pins (`GL_TEST`, 160,523 cycles, no divergence).
- **Receive margin.** Every receiver is driven by a stimulus generator with frequency error,
  per-edge jitter, duty-cycle distortion and glitches, frames back to back at the minimum legal
  gap, 1,000 random frames at the key points, in lockstep (`make jitter-sweep`,
  [`JITTER.md`](./JITTER.md)). It found two receivers that lost back-to-back frames
  (`manchester_rx`, `usb_ls_rx` at the USB minimum inter-packet gap) and `usb_ls_rx` sampling
  off centre, now fixed, and that the Manchester receivers, which do not recover the clock,
  fall short of 802.3's jitter tolerance scaled to their bit rate.
- **Outside decoders.** `make sigrok-check` records the pins of every test and decodes them
  with sigrok's protocol decoders; each check also corrupts one bit and must then fail
  ([`SIGROK.md`](./SIGROK.md)).
- **Differential fuzzing.** 101,064 cycles of constrained-random programs, Verilator against the
  Lean model, covering every opcode, ALU operation, codec command, branch, wait mode and host
  loader command (`test/fuzz_100k.cpp`).
- **Browser simulator.** The JavaScript engine in Plumb Studio is checked cycle-for-cycle against
  the Lean model over 242,969 cycles in 8 demos, and the demos that stand for shipped programs are checked to be those programs word for word (`make verify-playground`).

### 4.4 Bugs the flow caught

1. **Uninitialized instruction memory.** Fuzzing on Icarus (4-state) jumped to an unwritten
   address and read `X`. Lockstep against Lean flagged it on that cycle. Fix: reset all
   instruction memories, which matters on real silicon where flip-flops power up random.
2. **Ethernet FCS one cycle late.** The CRC lane's handoff drifted one cycle relative to the
   Manchester grid. The independent Ethernet decoder caught it; `manchester_crc32_single_step`
   now proves the codec advances once per bit.
3. **FIFO property failing before reset.** Adding the streaming FIFOs made PDR fail at cycle 0,
   before reset. The assertions were gated on a past-valid flag.
4. **Start-up glitches in the shipped firmware.** Proving the shipped `uart_tx` and
   `spi_master` from power-up showed they enabled their outputs one cycle before setting the
   idle level: the UART line went low and SPI CS_n asserted for one cycle. Every test had
   passed. Swapping two instructions fixes it, and the boot theorems prove it.
5. **Wrong bit rates.** Checking firmware timing against the 50 MHz clock showed the USB
   firmware at 2.08 Mbit/s instead of 1.5 (the simulated host used the same wrong period, so
   tests passed) and the Ethernet transmitter at 1 Mbit/s instead of 10; our own docs claimed
   10. USB is fixed; Ethernet needs hardware and is stated as 1 Mbit/s.
6. **Post-layout reset settling.** On the routed netlist with unit delays, outputs were `X` for
   1 ns before the first clock edge. The test harness now waits one reset cycle before sampling.

## 5. Physical implementation

Hardened with LibreLane 3.1.0.dev4 (`tt_tool.py --harden --pdk ihp-sg13cmos5l`). Full reports
are in [`docs/layout/`](./layout/).

![Routed IHP 130nm die](./layout/gds_render.png)

| | |
| --- | --- |
| Die | 1724 × 711 µm (8×4 tiles, 1.225 mm²) |
| Cells | 48,847 (4,808 flip-flops), plus 63,207 fill/decap |
| Utilization | 52% |
| Setup slack at 50 MHz | +1.91 ns slow corner (1.08 V, 125 °C); +6.77 ns typical |
| Hold | No violations at any corner |
| Power | 17.8 mW typical at 50 MHz |
| DRC / LVS / antenna | 0 / 0 / 0 |
| Tiny Tapeout precheck | 10/10 |

These results come from a local LibreLane run. Tiny Tapeout's own GitHub Actions flow (GDS,
precheck, gate-level test) also passes on the repository.

## 6. Software

- **Assembler** (`firmware/plumb_asm.py`): labels, constants, all opcodes and codec commands;
  outputs hex, JSON or SPI loader frames. A script checks that it produces the same words as the
  Lean reference programs (`make verify-asm`).
- **Host loader** (`firmware/rp2350_loader.py`): resets the chip, loads programs and crossbars,
  streams host data, and reads results back from the RP2350.
- **Simulator** (`firmware/plumb_sim.py`): runs any `.pasm` or `.con` program on the Lean model
  and prints an ASCII waveform.
- **Plumb Studio** ([browser](https://unbalancedparentheses.github.io/plumb/)): edit lane
  programs, type a UDP payload and download the resulting Ethernet frames as `.pcap`, and step
  through the CAN, USB and fault-injection demos.

To reproduce: `nix develop`, then `make all` (proofs, simulation, fuzzing, SAT, PDR) and
`make submission-check` (checks every deliverable).

## 7. Limitations and next steps

- **No hardware run yet.** The design places and routes on a Tang Nano 20K (Gowin GW2AR-18):
  76% of LUTs, timing met with a 49.5 MHz PLL (57.5 MHz maximum). On a ULX3S (ECP5) it reaches
  only 43.2 MHz. The next step is to run the USB keyboard against a real PC (`lsusb`, live
  keystrokes) and the Ethernet transmitter against a real NIC, and capture the wires with a
  logic analyzer.
- **Extend the proofs:** compose SPI, UART RX and WS2812B to the RTL's pins like UART TX; prove
  the SPI load sequence; prove the USB and full Ethernet programs.
- **SWD on a real Pico:** read its debug ID on the FPGA (simulation and lane-level proofs done).
- **64 instructions per lane** is the main limit on protocol complexity. An IHP SRAM macro would
  raise it.

## 8. How AI was used

We used AI heavily, and we want that to be clear. AI coding agents (Claude Code with Anthropic's
Claude models, Google's Antigravity, and other LLM agents) wrote much of the project under our
direction: architecture iteration, the LambdaHDL RTL, Lean proofs (including the whole-chip
refinement and the firmware-to-pins theorems), firmware, cocotb testbenches, the FPGA ports, the
browser simulator, and drafts of this document. People chose the design, set the goals, and
reviewed and decided what went in.

AI also got things wrong. Earlier AI-written documentation claimed 10 Mbit/s Ethernet (it is
1 Mbit/s), a USB bit rate that was right only at a different clock, and proofs of "the firmware"
that covered smaller reference programs, not the shipped ones. An audit in December 2026 found
these and we corrected them (CHANGELOG.md lists each one).

That is why we tried to make every important claim checkable by something other than the model
that wrote it: the Lean kernel, Yosys and SymbiYosys, the LibreLane/OpenROAD/Magic/Netgen/KLayout
sign-off flow, Tiny Tapeout's own CI, and protocol decoders written independently of the firmware.
Section 4 lists which claims rest on which of these, and which rest only on tests.
