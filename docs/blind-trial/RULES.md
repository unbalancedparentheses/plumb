# Blind protocol trial: rules

Written and committed before the draw. The commit that adds this file is public on GitHub
before drand round 6699566 is published (2026-12-04 21:00 UTC); its timestamp and the GitHub
push are the seal. Nothing in this directory changes after the draw except `RESULTS.md` and the
per-protocol folders.

## Question

Can someone who has never seen Plumb write firmware for a protocol nobody chose, using only
the public documentation and tools, on the chip as it is? The chip (`src/`) does not change
for this trial.

## Pool

`pool.txt`: the 48 decoders of [libsigrokdecode](https://github.com/sigrokproject/libsigrokdecode)
at commit `71f451443029322d57376214c330b518efd84f88` that read logic pins directly
(`inputs = ['logic']`; 68 decoders), minus the 20 in `excluded.txt`:

- 8 protocols Plumb already shipped before the trial (UART, SPI, I2C, CAN, 1-Wire link layer,
  WS281x, SWD, USB signalling);
- 9 measurement or display tools that are not protocols (counter, bitrate guess, jitter,
  timing, PWM, generic parallel bus, number interpretation, signature analysis, 7-segment);
- 3 that need more than 8 signal lines (GPIB, the Z80 and MCS-48 buses).

Infeasible protocols stay in the pool on purpose. If one is drawn and does not fit (too fast,
too many pins), that is a result and is published.

## Draw

`draw.py`: drand mainnet default chain (`8990e7a9…2ce`), round **6699566**. Each protocol's
key is SHA-256(randomness ‖ name); sort ascending, take the first **6**. Anyone can rerun it.

## Roles

For each drawn protocol, two separate agents that have never worked on Plumb and start with no
conversation history:

1. **Implementer.** Gets: the protocol's name and its role on the wire (below), the repository
   minus `docs/blind-trial/checkers/`, and public specifications it finds itself. It may not
   read the sigrok decoder used as the oracle (`decoders/<name>/` in libsigrokdecode), and is
   told so. It writes `firmware/programs/blind_<name>.pasm` (and Lean firmware only if it
   chooses), its own tests, and a note of every gap it hit in Plumb's documentation. Limit:
   4 hours of wall time; the time used is recorded.
2. **Checker.** Gets: the protocol's name and role, and public specifications. It does not see
   the implementer's firmware or notes. It writes an independent model of the far end of the
   wire and a cocotb test in `docs/blind-trial/checkers/` (kept out of the implementer's
   checkout until the implementer finishes).

Role on the wire: Plumb plays the side that drives the line (transmitter, controller, host,
encoder). If the protocol's normal use is receive-only for the device we emulate, Plumb
generates a valid signal and, where the protocol has one, also receives it.

## Pass criteria, per protocol

- **RTL:** the checker's test passes on Verilator in lockstep with the Lean model.
- **Gate level:** the same test passes on the routed netlist.
- **Outside decoder:** `sigrok-cli` with the pinned decoder decodes the pin capture to the
  expected frames, and a negative control (one corrupted bit) is decoded differently or
  rejected.

Outcome per protocol: **full** (all three, the full role), **subset** (all three on a stated,
documented subset), or **does not fit** (with the reason). Every outcome is published in
`RESULTS.md`, together with the implementer's wall time and documentation gaps. Gaps are then
fixed in the docs in a separate, later commit.
