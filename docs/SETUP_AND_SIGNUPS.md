# Plumb — Sign-Ups, Tool Setup & References

## 1. Competition Sign-Ups & Accounts

| Item | Link / Action | Status |
| --- | --- | --- |
| Jane Street sign-up form | https://docs.google.com/forms/d/e/1FAIpQLSeF7fq756MegxZRQxotBwUJYZx-cL9MrGjxV0z4uD_J0sADxQ/viewform *(updates only; sends no confirmation email)* | Pending |
| Final submission form | Will be added to the Jane Street blog post near Jan 18, 2027 (submit public GitHub repo link) | Not yet published |
| Competition questions | `asic-competition@janestreet.com` *(no pre-deadline design reviews)* | Confirmed |
| Tiny Tapeout Discord | https://discord.gg/rMmn8kXJng (`competitions` channel) | Pending |
| GitHub org & repo | Create **private** repo from https://github.com/TinyTapeout/ttihp-verilog-template (`main` branch), set `tiles: 8x4` in `info.yaml`, enable GitHub Actions; keep private during development and make public at submission (explicitly allowed by Jane Street) | Pending |
| Tiny Tapeout tile purchase | **Not needed to enter** — Jane Street funds tapeout for winners; GDS Actions run without buying tiles *(inferred; verify via email if unsure)* | Inferred |
| Lean Zulip | https://leanprover.zulipchat.com | Pending |
| LLM / coding-assistant accounts | Team choice — document AI usage honestly in the final write-up as requested by Jane Street | Team choice |

---

## 2. Local Toolchain Installation

### Lean 4 + Sparkle
```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
# Then add Sparkle (https://github.com/Verilean/sparkle) as a Lake dependency in lean/lakefile.lean
```

### Simulation & Testbench (`cocotb` + `pytest`)
```bash
pip install cocotb pytest
```

### OSS CAD Suite (Yosys, nextpnr-ecp5, SymbiYosys, Verilator, Icarus Verilog, openFPGALoader, GTKWave)
Download the latest nightly build for your OS from https://github.com/YosysHQ/oss-cad-suite-build, extract it, and activate:
```bash
source oss-cad-suite/environment
```

### Waveform & Logic Analyzer Tools
- **Surfer waveform viewer:** https://surfer-project.org
- **sigrok / PulseView** (logic analyzer capture & protocol decoders): install via system package manager or https://sigrok.org

### Local ASIC Hardening (Backup for GitHub Actions 6-hour Limit)
- **LibreLane local hardening guide:** https://tinytapeout.com/guides/local-hardening/

---

## 3. Verified Facts & Corrections (Checked Nov 26, 2026)

- **Deadline, tiles, process, winners:** Jan 18, 2027 deadline; 8×4 tiles final as of Jane Street's Nov 9 update; IHP CMOS5L on `ttihp-verilog-template`'s `main` branch; ~4 winners taped out on the March 2027 shuttle.
- **Winners announced:** Early February 2027.
- **Silicon delivery:** Tiny Tapeout lists **TTIHP27a** shipping around **Q1 2028** (not 2027).
- **Software is required:** An assembler/toolchain plus example programs is an explicit competition deliverable, not an optional bonus.
- **Registering ≠ entering:** The Google Form is for updates only; actual entry happens through the final submission form published later.
- **Open question to test in Week 0–1:** Confirm Sparkle-generated Verilog passes the Tiny Tapeout IHP LibreLane flow and precheck cleanly.

---

## 4. Key References

- Jane Street competition post & FAQ: https://blog.janestreet.com/protocol-emulator-asic-competition/
- Tiny Tapeout competition page, pinouts, Pmod specs, FPGA-to-ASIC guide, shuttle schedule: https://tinytapeout.com
- IHP Verilog submission template: https://github.com/TinyTapeout/ttihp-verilog-template
- Adding an IHP SRAM macro to a CMOS5L tile (Ken Pettit): search Tiny Tapeout / Ken Pettit CMOS5L SRAM walkthrough
- Sparkle (Lean 4 HDL): https://github.com/Verilean/sparkle
- Concrete (LambdaClass verified systems language): https://github.com/lambdaclass/concrete

---

## 5. Ecosystem & People to Connect With

Useful collaborators, advisors, and prior-art references in Lean-verified hardware:

- **Junji Hashimoto** (`@junjihashimoto3` / `Verilean/sparkle`) — Creator of Sparkle; top priority contact for Sparkle + Tiny Tapeout flow questions.
- **Satnam Singh** (`@satnam6502`, Harmonic) — Lean hardware DSL with layout proofs (Ruby/Lava lineage).
- **Jason Hickey** (`github.com/jyh`) — SaltWorks & Lean-to-SAT Tiny Tapeout designs; direct real-silicon lessons on what fails when parts aren't verified.
- **LFG Labs (`leanSilicon LSC-1`)** (`github.com/lfglabs-dev/lean-silicon`) — Lean-verified coprocessor running on ULX3S and targeting Tiny Tapeout.
- **Competition benchmarks to watch:** Tave La Rocque (`github.com/tavelarocque/protocol-emulator`), Matthew Cranny (`mcranny.net/protocol-emulator`), Brentius (`@brentius_`, *Metronome V4*).
