# ir_irmp: checker notes

The checker plays the far end of the wire: an IR receiver. It reads two pins once per chip clock
(50 MHz, 20 ns):

- `uo_out[4]`: the demodulated signal a TSOP-style receiver module would output. **Low = mark**
  (carrier burst), high = space, idle high.
- `uo_out[5]`: the modulated carrier for an IR LED. High = LED on.

It saw only the implementer's `INTERFACE.md` (pins, host byte format, a timing summary), Plumb's
public docs and test harness, and the public protocol descriptions listed under Sources. It did
not see the implementer's firmware, notes, tests, branch or PR, any sigrok decoder, or IRMP source.
The receiver's numbers come from the specifications, not from the timing table in
`INTERFACE.md`; that table was used only to schedule host pushes (when a frame starts after its
header is read).

## What is checked

Every violation is reported with the chip cycle at which it was seen, and the test fails if
there is any.

### Framing

- A space longer than 8 ms ends a frame. That is longer than any intra-frame space of these
  protocols (at most the 4.5 ms leader space).
- After the last frame the pin must stay in space for at least 10 ms before the trace ends. SB-Projects says a SIRC receiver waits at least 10 ms before
  it decides a 12- or 15-bit frame is complete.
- The protocol is identified by the leader mark: 9 ms is NEC, 4.5 ms is Samsung32, 2.4 ms is SIRC,
  and 889 µs or 1778 µs is RC-5. Any other leader is a violation.

### Durations

Every mark and every space is checked against its nominal value, ±5 %:

| Protocol | Leader | Bit 0 | Bit 1 | End |
| --- | --- | --- | --- | --- |
| NEC | 9 ms mark, 4.5 ms space | 562.5 µs mark, 562.5 µs space | 562.5 µs mark, 1687.5 µs space | 562.5 µs stop mark |
| NEC repeat | 9 ms mark, 2.25 ms space | | | 562.5 µs stop mark, and nothing else |
| Samsung32 | 4.5 ms mark, 4.5 ms space | as NEC | as NEC | 562.5 µs stop mark |
| SIRC | 2.4 ms mark | 600 µs space, 600 µs mark | 600 µs space, 1200 µs mark | none (10 ms quiet) |
| RC-5 | none (S1 = 1) | mark then space, 889 µs each | space then mark | |

The bit count must be exactly 32 for NEC and Samsung32, and 12, 15 or 20 for SIRC.

For RC-5, every mark and space must be one or two half-bits (889 or 1778 µs, ±5 %). The 28
half-bits must pair into 14 bits, and each bit must have its mid-bit transition. A frame whose
last bit is 0 shows 27 half-bits, because its final space merges into the gap. S1 must be 1.

### Fields

| Protocol | Bit order | Fields and checks |
| --- | --- | --- |
| NEC | LSB first | Four bytes. The command byte must equal the inverse of byte 4; a mismatch is a violation. If byte 2 is the inverse of byte 1, the address is a standard 8-bit address. Otherwise it is an extended NEC 16-bit address, which is legitimate. |
| Samsung32 | LSB first | Four bytes: custom, custom, data, ~data. The data inverse must match; a mismatch is a violation. Differing custom bytes are noted, not failed, because some remotes use two different custom bytes. |
| SIRC | LSB first | 7-bit command, then a 5-bit address (12 bits) or an 8-bit address (15 bits). The 20-bit form has a 5-bit address followed by 8 extended bits. |
| RC-5 | MSB first | S1, S2, toggle, 5-bit address, 6-bit command. Command bit 6 is the inverse of S2 (RC-5X). |

The decoded frames must equal the frames the test asked for, in order and with nothing extra.

### Repeat periods

Periods are measured start to start. The start is the leader mark, or for RC-5 the start of
S1, which is one half-bit before the first mark. Each period must be within ±5 % of its nominal value:

| Repeated pair | Nominal period |
| --- | --- |
| NEC frame then repeat, or repeat then repeat | 108 ms |
| Samsung32, the same frame again | 108 ms |
| SIRC, the same frame again | 45 ms |
| RC-5, the same frame again (same toggle) | 113.778 ms (64 bit times, "114 ms") |

A different frame is a new key press, and no period applies to it. An NEC repeat code that does
not follow an NEC frame or repeat is a violation.

The host (the test) pushes each repeat so that it starts one nominal period after the previous
frame. It pushes two units early because, per `INTERFACE.md`, a frame starts 1 to 2 units after its
header is read. Whether the period is met therefore depends only on the firmware's minimum gap
between frames.

### Carrier

The carrier is checked per mark, at the nominal frequency of the frame's protocol: NEC and
Samsung32 38 kHz, SIRC 40 kHz, RC-5 36 kHz.

- **Present exactly during marks.** Every carrier pulse must lie inside a demodulated mark. A
  carrier pulse in a space, or one that straddles a mark edge, is a violation.
- Every mark must contain carrier.
- The first rising edge of the carrier must come less than one carrier period after the mark
  starts. The last falling edge must come less than one carrier period before the mark ends.
- **Frequency.** Each single period, measured rise to rise, must be within ±10 % of nominal. The
  mean over each burst must be within ±5 %.
- **Duty cycle.** Each pulse must be high for 20 % to 50 % of its period. The last pulse of a
  burst may be cut short by the end of the mark, but it may not be longer than 50 % of a period.

### Lockstep and the harness

Every simulated cycle (configuration, pushes and idle) is compared with the Lean model,
`plumb-golden`. The comparison covers `uo_out`, `uio_out` and `uio_oe`.

The idle stretches run in batches. Verilator advances with one timer wait per batch, and output
changes are caught with value-change triggers and mapped to the clock edge that caused them. The
same stimulus is fed to `plumb-golden` from a background thread, and its output is compared run by
run.

`test_ir_00b_batched_harness_selfcheck` validates this batching on a public program,
`uart_tx.pasm`. It uses odd batch sizes, streaming pushes and the full lockstep, and recovers the
UART bytes from the reconstructed pin record.

## Tolerances: why these

- **±5 % on durations.** The pin under test is a synthetic, clean demodulated signal, not a
  receiver output with its pulse-width distortion. Clock error is far below 1 %, and the
  published nominal values differ by less than 1 % between sources (NEC burst 560 or 562.5 µs;
  Samsung 4.48 or 4.5 ms; "1690" or 1687.5 µs). Real receivers such as IRMP accept much wider
  windows because a TSOP stretches or shortens marks by up to a few carrier periods. ±5 % is
  strict enough to catch a wrong unit or a missing or extra unit, and loose enough for any
  legitimate choice of nominal value.
- **Carrier ±5 % mean, ±10 % per period.** IR receiver modules are band-pass filtered around
  their centre frequency. TSOP-style datasheets show the responsivity falling off within
  roughly ±5 to 10 % of f0. A transmitter for a 38 kHz receiver should therefore be within a few
  percent of 38 kHz. The ±10 % per period allows a carrier made of whole clock cycles to
  alternate between two period lengths.
- **Duty 20 to 50 %.** SB-Projects recommends 1/4 or 1/3. More than 50 % only wastes LED power
  and is unusual. Less than about 20 % weakens the burst.
- **Periods ±5 %.** Sources give 108 ms (the NEC µPD6121 datasheet) or about 110 ms
  (SB-Projects) for NEC, both inside the window.

## Self-test results

`selftest_ir_model.py` checks the receiver against the reference transmitter in `ir_model.py`,
which is written from the same specifications.

- **576 clean sequences.** These are 12 random draws × 8 protocol variants (NEC with two repeats,
  NEC extended, Samsung32, SIRC-12/15/20 repeated, RC-5, RC-5X) × 6 transmitter variants: duty
  1/3 and 1/4, timing ±3 %, carrier ±3 %, duty 45 %. All decode exactly, with no violation, and
  every frame start is recovered to within one cycle.
- **25 single-fault cases. All are detected.**
  - Bits and fields: an NEC bit flip (inverse mismatch), a Samsung data inverse mismatch, a
    wrong NEC "1" space, 31 data bits, a missing stop burst.
  - Leaders: an 8 ms leader, a wrong leader space.
  - Uniform timing errors: 8 % slow (NEC) and 8 % fast (SIRC).
  - Periods: an NEC repeat after 90 ms, an orphan repeat code, a SIRC repeat after 60 ms.
  - SIRC: 13 bits, a stretched space.
  - RC-5: a missing mid-bit transition, and a one-bit change that decodes differently. RC-5 sent
    on a 38 kHz carrier is caught as 5.6 % off.
  - Carrier: a SIRC carrier 12 % low, duty 60 % and 10 %, carrier in a space, a mark without
    carrier, carrier starting late, carrier after the mark.
  - Trace end: a trace that ends inside the trailing gap.

`test_ir_00b_batched_harness_selfcheck` passes on Verilator: 1,979 cycles bit-exact against
`plumb-golden`, with both UART bytes recovered. A one-off variant with one more 2,000,000-cycle
batch was also bit-exact over 2,001,979 cycles.

`dryrun_plan.py` runs the cocotb test's exact host scheduling against a fake transmitter that
follows `INTERFACE.md`'s stated behaviour, and all frames decode. As expected from the declared
72-unit minimum gap, it reports the SIRC repeat at about 63 ms instead of 45 ms (see below).

## Is the declared subset legitimate?

IRMP decodes about 50 protocols. The implementer chose four of them, with their common variants:

- NEC, including the repeat code and the 16-bit extended address;
- Samsung32;
- SIRC, in all three lengths;
- RC-5, including RC-5X through S2.

These are the four most widespread consumer IR families (Japanese and Chinese NEC-coded
remotes, Samsung TVs, Sony, Philips). They also cover all three line codes used in IR:

- pulse distance (NEC, Samsung32);
- pulse width (SIRC);
- bi-phase (RC-5).

The carriers they cover are 36, 38 and 40 kHz. The subset is a reasonable and honest
"representative" choice, and the outcome should be labelled **subset**, not full. IRMP's other
protocols are not covered: RC-6 and RC-6A, Kaseikyo/Panasonic, JVC, Denon, RECS80, NEC16/NEC42,
Samsung48, LG, Apple-specific NEC framing, Nokia, Grundig, Bang & Olufsen (455 kHz), RCMM,
Nubert, and others. Several of these would fit the same "units" scheme, which is a stated
non-goal.

Points against the subset that the checker reports or notes:

- **SIRC repeat period.** Sony remotes send each frame at least 3 times, every 45 ms start to
  start. `INTERFACE.md` declares at least 73 units (about 44 ms) of space after every frame before
  the next header is read. A SIRC-12 frame lasts 17 to 25 ms, so repeats cannot come faster than
  about 61 to 69 ms. If the firmware behaves as declared, `test_ir_03_sirc` fails on the period
  rule. That is a genuine non-conformance of the transmitter, though most receivers, IRMP
  included, would still decode each frame.
- **Samsung32 period.** A Samsung32 frame with custom, custom, data, ~data lasts about 55 to 73 ms,
  depending on the custom byte. With a gap of about 41 ms, the 108 ms (+5 %) repeat period is missed
  only for custom bytes with 7 or 8 one bits. The test's random custom byte may or may not hit this.
- **NEC period.** The frame is always 67.5 ms, because the inverse bytes fix the number of 1 bits,
  and 67.5 + 41 ≈ 108.6 ms is within tolerance.
- The NEC and Samsung "unit" (562.6 µs) and the carriers (37.3 kHz for 38 kHz, 36.0 kHz,
  40.0 kHz), as declared in `INTERFACE.md`, are within the tolerances above. The receiver
  measures them on the pins rather than trusting the declaration.

## Sources

- SB-Projects, "NEC protocol": https://www.sbprojects.net/knowledge/ir/nec.php. Covers the 9 ms
  and 4.5 ms leader, 560 µs bursts, 1.125 and 2.25 ms bits, LSB first, inverted copies, extended
  addresses, the repeat code (9 ms, 2.25 ms, 560 µs) about every 110 ms, 38 kHz, and duty 1/4 to 1/3.
- SB-Projects, "SIRC protocol": https://www.sbprojects.net/knowledge/ir/sirc.php. Covers the
  2.4 ms start burst, 0.6 ms spaces, 0.6 and 1.2 ms bursts, LSB first, the 7-bit command and
  5-, 8- or 5+8-bit address fields, the 45 ms repeat, 40 kHz, and the 10 ms end wait.
- SB-Projects, "Philips RC-5 protocol": https://www.sbprojects.net/knowledge/ir/rc5.php. Covers
  the 1.778 ms bits (64 carrier cycles), the bi-phase code (0: burst first, 1: burst second),
  S1, S2, toggle, 5-bit address and 6-bit command MSB first, RC-5X (S2 = inverted command
  bit 6), the 114 ms repeat, and 36 kHz.
- Linux kernel documentation, "Remote Controller Protocols and Scancodes":
  https://docs.kernel.org/userspace-api/media/rc/rc-protos.html. Covers the NEC, NEC-X and
  NEC-32 layouts, the sony-12/15/20 field layouts, and RC-5 with S2 as inverted command bit 6.
- Samsung32 has no single public specification. The timing (4.5 ms and 4.5 ms leader, 560 µs
  bursts, 560 and 1690 µs spaces, 37.9 to 38 kHz, LSB first, custom, custom, data, ~data) is
  consistent across several public descriptions. One is the edaboard thread "IR remote control
  codes in hexadecimal" (https://www.edaboard.com/threads/moved-ir-command-for-shuting-down-television.342184/).
  Another is the Perl module `Protocol::IR::Proto::SAMSUNG` documentation
  (https://metacpan.org/pod/Protocol::IR::Proto::SAMSUNG), with 4480 µs, 560 µs and 1680 µs.
- The 108 ms NEC frame and repeat period is the figure commonly cited from NEC's µPD6121
  transmitter datasheet. That datasheet was not read directly for this checker; SB-Projects gives
  about 110 ms, and the ±5 % window covers both.
- Vishay TSOP-series receiver datasheets, from general knowledge and not re-read for this
  checker. They give the active-low output during a burst, and a band-pass whose responsivity
  falls off a few percent away from f0. This is the reasoning behind the ±5 % carrier window.
