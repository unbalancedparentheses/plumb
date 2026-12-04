# Blind protocol trial: the draw

- Rules and pool sealed in commit `3fc703c` (2026-12-04 18:20 UTC), before the round existed.
- drand mainnet default chain `8990e7a9aaed2ffed73dbd7092123d6f289930540d7651336225dc172e51b2ce`, round **6699566** (2026-12-04 21:00 UTC).
- Randomness: `523bddb73a34ab937a61af4bad113854f79e9860c3ccee38020697ede7a9bea4`
- Signature: `b8bd663054544e6cfc9b0941139fa3975cc6e4becd2dc99afc772451eaadd93e2aa58e27597369c8d9f1ad7d6e5dfaf0075c84c92cefe31469ddb6f8db4da58ba79aae37a2397662edd206d959b9665903b96f1cce1f48e9e0cc21313a62c7a7`
- Fetched from `api.drand.sh` by `draw.py` and cross-checked against `drand.cloudflare.com`; both relays agree.

Drawn, in order (key = SHA-256(randomness ‖ name), ascending):

1. `lpc`: Intel Low Pin Count bus
2. `usb_power_delivery`: USB Power Delivery (BMC on the CC line)
3. `dali`: DALI lighting control
4. `cec`: HDMI CEC
5. `ir_irmp`: infrared remote protocols (IRMP)
6. `pjdl`: PJON PJDL single-wire link

Reproduce: `python3 -I docs/blind-trial/draw.py`.

Procedure note (does not change the rules): the checker for a protocol must load the implementer's
program and drive it, so it needs the program's pin assignment and how the host supplies payload. The
implementer writes these in `docs/blind-trial/<name>/INTERFACE.md`; the checker receives that file
only, never the firmware or the implementer's notes. This is recorded again in `RESULTS.md`.
