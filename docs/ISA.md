# Plumb ISA v1 Specification

**Status:** Frozen v1.0 (Week 1 spec)  
**Source of truth:** `lean/Plumb/Spec/ISA.lean`

Plumb is a 4-lane, cycle-exact, 16-bit protocol processor architecture designed so that:
1. Every instruction has a **deterministic, provable cycle count** (`1` cycle unless explicit `delay` or `WAIT*` stall).
2. All lane execution, pin routing, event signaling, and line-coding semantics are formalized in **Lean 4** and proven bit-exact against **LambdaHDL** RTL.
3. Common and stretch protocols (UART, SPI, I2C, Low-Speed USB, 1-Wire, MitM/fault injection) fit comfortably within 64 instructions per lane.

---

## 1. Lane Architectural State (72 bits / lane)

Each of the 4 lanes (`laneId ∈ 0..3`) maintains identical independent state, reset to `0` on `rst_n == 0` (or host soft-reset):

| Field | Width | Bit Slice (Packed `BitVec 72`) | Description |
| --- | --: | --- | --- |
| `pc` | 6 | `[5:0]` | Program counter (`0..63`, wraps modulo 64) |
| `r0` | 8 | `[13:6]` | General / shift / data register 0 |
| `r1` | 8 | `[21:14]` | General / loop counter register 1 |
| `r2` | 8 | `[29:22]` | General / baud/bit-period register 2 |
| `r3` | 8 | `[37:30]` | General / status / codec / event register 3 |
| `outPin` | 4 | `[41:38]` | Lane logical output pins `o[3:0]` |
| `outOe` | 4 | `[45:42]` | Lane logical output enables `oe[3:0]` (`1` = drive, `0` = Hi-Z) |
| `delay` | 8 | `[53:46]` | Post-instruction cycle countdown (`> 0` stalls and decrements by 1) |
| `evtOut` | 4 | `[57:54]` | 1-cycle inter-lane event pulse (auto-cleared on next active cycle) |
| `prevInPin` | 4 | `[61:58]` | Previous cycle's `inPin[3:0]` (for rising/falling edge detection) |
| `carry` | 1 | `[62]` | Carry / borrow / sampled-bit / comparison / codec-bit flag |
| `hostTx` | 8 | `[70:63]` | Lane-to-host 8-bit data/status register |
| `hostTxVld` | 1 | `[71]` | Strobe/flag indicating `hostTx` updated |

### Instruction Memory
- **64 × 16-bit instructions per lane** (256 instructions total across 4 lanes).
- Single-cycle combinational read from `imem[lane][pc]` — zero inter-lane fetch contention.
- Loaded over the RP2350 32-bit SPI configuration interface when `cfg_mode = 1`.

---

## 2. Cycle Timing Semantics

On every rising clock edge where the lane is enabled (`!cfg_mode && lane_en[i]`):
1. `prevInPin` ALWAYS updates to the current `inPin[3:0]`.
2. `evtOut` ALWAYS clears to `0` unless the instruction executed this cycle is `EVTOUT`.
3. **If `delay != 0`:** `delay ← delay - 1`; all other architectural state (`pc`, `r0..r3`, `outPin`, `outOe`, `carry`, `hostTx`) is held unchanged.
4. **If `delay == 0`:** Fetch `inst = imem[pc]` and execute it atomically in 1 clock cycle.

> **Timing theorem property:** Any straight-line sequence of non-waiting instructions `I_0, I_1, ..., I_{k-1}` with inline delays `d_0, ..., d_{k-1}` executes in **exact** `∑ (1 + d_j)` clock cycles. Proved for every program in `lean/Plumb/Proofs/ExactTiming.lean` (`block_exact_timing`), lifted to the chip and the RTL (`chip_block_exact_timing`, `rtl_block_exact_timing`). There, "straight-line" excludes `WAITPIN`, `WAITEVT` mode 0, `JMP`, `DJNZ` and `WAITR`; the inline delay is `imm8` for `NOP`, `imm[7:2]` for `OUTBIT`/`INBIT`, else 0.

At the 50 MHz design clock one cycle is 20 ns, so wire timings are written in cycles. `NOP d`
covers up to 256 cycles (5.12 µs), `WAITR r` takes the wait from a register, so a rate can be a
parameter, and `NOP`/`DJNZ` loops cover longer times. The shipped programs use these timings:

| Program | Timing at 50 MHz |
| --- | --- |
| `ws2812_tx` | 62 cycles per bit (1.24 µs); high 20 cycles (0.40 µs) for a 0, 40 (0.80 µs) for a 1; reset/latch 15,060 cycles (301 µs, more than the 280 µs of current parts) |
| `i2c_master` | Words 2 and 3 set SCL: default 500 cycles per bit (100 kHz, tLOW 5.1 µs, tHIGH 4.9 µs); `LDI r2, 60` / `LDI r3, 43` give 125 cycles (400 kHz) |
| `onewire_master` | Standard speed: reset 500 µs low, 482 µs released, presence sampled at 70 µs; 70 µs slots, write-1 low 6 µs, write-0 low 64 µs, read sampled at 13 µs |
| `can_20_tx` | 100 cycles per bit (500 kbit/s); stuffing through the CRC, then CRC delimiter, ACK slot (sampled at 50 %), ACK delimiter, 7 EOF bits and intermission, all recessive |

---

## 3. 16-Bit Instruction Format

```text
 15  14  13  12 | 11  10 |  9   8 |  7   6   5   4   3   2   1   0
+---------------+--------+--------+-------------------------------+
|    op [3:0]   | rd[1:0]| rs[1:0]|           imm [7:0]           |
+---------------+--------+--------+-------------------------------+
```

### Complete Opcode Table (16 Opcodes)

| Op | Mnemonic | Fields | Semantics (`delay == 0`) |
| :-: | --- | --- | --- |
| `0x0` | `NOP` / `DELAY imm8` | `imm8` | `delay ← imm8`; `pc ← pc + 1`. (`imm8 = 0` is 1-cycle `NOP`.) |
| `0x1` | `LDI rd, imm8` | `rd`, `imm8` | `reg[rd] ← imm8`; `pc ← pc + 1`. |
| `0x2` | `ALU sub, rd, rs` | `rd`, `rs`, `sub = imm[3:0]` | ALU op on `reg[rd]` and `reg[rs]` (see §3.1); `pc ← pc + 1`. |
| `0x3` | `ADDI rd, imm8` | `rd`, `imm8` | `{carry, reg[rd]} ← (0 ++ reg[rd]) + (0 ++ imm8)`; `pc ← pc + 1`. |
| `0x4` | `SETPIN val4, mask4` | `val = imm[7:4]`, `mask = imm[3:0]` | `outPin ← (outPin & ~mask) \| (val & mask)`; `pc ← pc + 1`. |
| `0x5` | `SETOE oe4, mask4` | `oe = imm[7:4]`, `mask = imm[3:0]` | `outOe ← (outOe & ~mask) \| (oe & mask)`; `pc ← pc + 1`. |
| `0x6` | `OUTBIT rd, pin, mode` | `rd`, `pin=rs`, `dly=imm[7:2]`, `oeSel=imm[1]`, `msb=imm[0]` | Extracts bit `b = msb ? reg[rd][7] : reg[rd][0]`; shifts `reg[rd]` (`msb ? <<1 : >>1`); `carry ← b`; writes `b` to `oeSel ? outOe[pin] : outPin[pin]`; `delay ← dly`; `pc ← pc + 1`. |
| `0x7` | `INBIT rd, pin, mode` | `rd`, `pin=rs`, `dly=imm[7:2]`, `peek=imm[1]`, `msb=imm[0]` | Samples `b = inPin[pin]`; `carry ← b`; if `!peek`, shifts `b` into `reg[rd]` (`msb ? {reg[rd][6:0], b} : {b, reg[rd][7:1]}`); `delay ← dly`; `pc ← pc + 1`. |
| `0x8` | `WAITPIN cond, pin, dly` | `cond=rd`, `pin=rs`, `dly=imm8` | Condition on `inPin[pin]` vs `prevInPin[pin]`: `0`=low (`0`), `1`=high (`1`), `2`=rising (`0→1`), `3`=falling (`1→0`). If true: `delay ← dly`, `pc ← pc + 1`. Else: stall (`pc ← pc`). |
| `0x9` | `JMP cond, rd, target6` | `cond=rd`? *(Note below)* | Encoding uses `rd = cond[1:0]`, `rs = regIdx[1:0]`, `target = imm[5:0]`: `cond=0` always, `cond=1` if `reg[rs] != 0`, `cond=2` if `reg[rs] == 0`, `cond=3` if `carry == 1`. Taken: `pc ← target`; else `pc ← pc + 1`. |
| `0xA` | `DJNZ rd, target6` | `rd`, `target=imm[5:0]` | `next ← reg[rd] - 1`; `reg[rd] ← next`; if `next != 0` then `pc ← target` else `pc ← pc + 1`. |
| `0xB` | `WAITR rd` | `rd` | `delay ← reg[rd]`; `pc ← pc + 1`. |
| `0xC` | `EVTOUT mask4` | `mask = imm[3:0]` | `evtOut ← mask`; `pc ← pc + 1`. |
| `0xD` | `WAITEVT mode, mask4` | `mode=rd`, `mask=imm[3:0]` | `mode=0`: wait until `(evtIn & mask) != 0`, then `pc ← pc + 1` (else stall). `mode=1`: `carry ← ((evtIn & mask) != 0)`, `pc ← pc + 1`. `mode=2`: `r3 ← {4'b0, evtIn}`, `pc ← pc + 1`. |
| `0xE` | `CODEC cmd, rd` | `rd`, `cmd=imm[3:0]` | Issues command to shared CRC/LFSR/line-codec unit (see §4); `pc ← pc + 1`. |
| `0xF` | `HOST_IO sub, rd` | `rd`, `sub=rs` | `sub=0`: `hostTx ← reg[rd]`, `hostTxVld ← 1`; `sub=1`: `reg[rd] ← hostRx`, `carry ← hostRxVld`; `sub=2`: `reg[rd] ← {4'b0, inPin}`; `sub=3`: `outPin ← reg[rd][3:0]`, `outOe ← reg[rd][7:4]`. `pc ← pc + 1`. |

### 3.1 ALU Sub-Operations (`op = 0x2`, `sub = imm[3:0]`)

| `sub` | Name | Operation |
| :-: | --- | --- |
| `0x0` | `MOV` | `reg[rd] ← reg[rs]` |
| `0x1` | `ADD` | `{carry, reg[rd]} ← reg[rd] + reg[rs]` |
| `0x2` | `SUB` | `carry ← (reg[rd] < reg[rs])`; `reg[rd] ← reg[rd] - reg[rs]` |
| `0x3` | `AND` | `reg[rd] ← reg[rd] & reg[rs]` |
| `0x4` | `OR` | `reg[rd] ← reg[rd] \| reg[rs]` |
| `0x5` | `XOR` | `reg[rd] ← reg[rd] ^ reg[rs]` |
| `0x6` | `INC` | `{carry, reg[rd]} ← reg[rd] + 1` |
| `0x7` | `DEC` | `carry ← (reg[rd] == 0)`; `reg[rd] ← reg[rd] - 1` |
| `0x8` | `SHL` | `carry ← reg[rd][7]`; `reg[rd] ← {reg[rd][6:0], 1'b0}` |
| `0x9` | `SHR` | `carry ← reg[rd][0]`; `reg[rd] ← {1'b0, reg[rd][7:1]}` |
| `0xA` | `SHLC` | `carry ← reg[rd][7]`; `reg[rd] ← {reg[rd][6:0], carry}` |
| `0xB` | `SHRC` | `carry ← reg[rd][0]`; `reg[rd] ← {carry, reg[rd][7:1]}` |
| `0xC` | `NOT` | `reg[rd] ← ~reg[rd]` |
| `0xD` | `CMPEQ` | `carry ← (reg[rd] == reg[rs])` |
| `0xE` | `CMPLT` | `carry ← (reg[rd] < reg[rs])` |
| `0xF` | `SETC` | `carry ← imm[4]` (load constant 0 or 1 into `carry`) |

---

## 4. Shared CRC / LFSR / Line-Codec Unit (`op = 0xE`)

One shared codec engine is accessible to any lane (lowest lane index wins on simultaneous same-cycle requests). State is packed in **80 bits**:
- `crc[31:0]`, `poly[31:0]`, `mode[3:0]`, `nrziState`, `onesCnt[2:0]`, `lastOut`, `stuffReq`, `rxNrzi`, `crc32En`, `pad[3:0]`.

| `cmd` | Name | Action |
| :-: | --- | --- |
| `0x0` | `CODEC_RESET` | `crc ← mode[0] ? 0x0000FFFF : 0x0000001F`; `crc32En ← 0`; `nrziState ← 1` (USB J idle / Manchester phase 1); `rxNrzi ← 1`; `onesCnt ← 0`; `stuffReq ← 0` |
| `0x1` | `CODEC_POLY_LO` | `poly[7:0] ← reg[rd]` |
| `0x2` | `CODEC_POLY_HI` | `poly[15:8] ← reg[rd]` |
| `0x3` | `CODEC_MODE` | `mode ← reg[rd][3:0]` (`b0`: CRC16 vs CRC5, `b1`: NRZI en, `b2`: bit-stuff en, `b3`: IEEE 802.3 Manchester) |
| `0x4` | `CODEC_FEED` | Feeds `carry` bit into reflected 16-bit or 32-bit CRC shift register (`crc32En`) + NRZI encoder (`0` toggles `nrziState`, `1` holds `nrziState`) + bit-stuff counter (`onesCnt` increments on `1`, resets on `0`; `stuffReq ← (onesCnt == 6)`). In Manchester mode (`mode[3]=1, mode[1]=0`), CRC steps only on the first half-bit (`nrziState == 1`) so two `CODEC_FEED` calls emit exact IEEE 802.3 `(~~~b, b)` and advance CRC-32 once per bit. Lane receives `carry ← outBit` and `r3[0] ← stuffReq`. |
| `0x5` | `CODEC_CRC_LO` | `reg[rd] ← crc[7:0]` |
| `0x6` | `CODEC_CRC_HI` | `reg[rd] ← crc[15:8]` |
| `0x7` | `CODEC_NRZI_DEC` | Decodes NRZI wire bit in `carry`: `decoded = (carry == rxNrzi) ? 1 : 0`; updates `rxNrzi ← carry`; returns `carry ← decoded`. |
| `0x8` | `CODEC_STUFF_BIT` | Inserts stuffed `0` into NRZI encoder (`nrziState ← ~nrziState`, `onesCnt ← 0`, `stuffReq ← 0`) without touching CRC; returns `carry ← nrziState`. |
| `0x9` | `CODEC_CRC_RAW` | Feeds `carry` into 16/32-bit CRC only (without advancing NRZI/stuffing); `carry ← crc[0]`. |
| `0xA` | `CODEC_POLY_B2` | `poly[23:16] ← reg[rd]` |
| `0xB` | `CODEC_POLY_B3` | `poly[31:24] ← reg[rd]` |
| `0xC` | `CODEC_CRC_B2` | `reg[rd] ← crc[23:16]` |
| `0xD` | `CODEC_CRC_B3` | `reg[rd] ← crc[31:24]` |
| `0xE` | `CODEC_RESET_32` | Initializes IEEE 802.3 Ethernet CRC-32 in 1 cycle: `crc ← 0xFFFFFFFF`, `poly ← 0xEDB88320`, `crc32En ← 1`, `nrziState ← 1`, `onesCnt ← 0`, `stuffReq ← 0`. |

---

## 5. Host Configuration & Loader Protocol (`cfg_mode = ui_in[7]`)

When `ui_in[7] == 1`:
- All lanes pause execution.
- `ui_in[6]` = `cfg_sclk` (rising-edge sampled inside `clk`), `ui_in[5]` = `cfg_mosi`.
- Every 32 rising edges of `cfg_sclk` commits a 32-bit MSB-first command:
  - `0x1`: Write IMEM — `lane = w[25:24]`, `addr = w[21:16]`, `inst = w[15:0]`. Also steps that lane's load-time checker and clears `lane_en[lane]` (see below).
  - `0x2`: Set Lane Enable Mask — `lane_en = w[3:0] & allow`, where `allow[k]` is set only if lane `k`'s program passed the load-time checker and its PC is inside the program, or the debug override is on (see below)
  - `0x3`: Set Output Crossbar — `phys_out = w[19:16]`, `log_src = w[3:0]`
  - `0x4`: Set Input Crossbar — `log_in = w[19:16]`, `phys_src = w[3:0]`
  - `0x5`: Push Host RX Byte — `lane = w[25:24]`, `data = w[7:0]` (pushes into that lane's **4-deep circular hardware FIFO**; accepted in BOTH `cfg_mode == 1` AND non-halting live streaming mode when `stream_en == 1`!)
  - `0x6`: Soft-reset lane states & codec (preserves IMEM, FIFOs, and crossbar config)
  - `0x7`: Select Readback Lane — `readback_lane = w[1:0]`; `w[2] = 0`: that lane's `HOST_TX` byte, `w[2] = 1`: its checker status byte (exposed on `uo_out[7:0]` while `cfg_mode == 1`)
  - `0x8`: Set Live Streaming Mode — `stream_en = w[0]` (default `0` on reset; when `1`, allows non-halting `0x5` Host RX FIFO pushes over `ui_in[6:5]` while `cfg_mode == 0` with zero lane stall and guaranteed IMEM/crossbar immutability!)
  - `0x9`: Configure the 10BASE-T transmit serializer — `en = w[0]`, `fcs = w[1]`, `src_mask = w[5:2]`, `tx_lane = w[7:6]`, `h1 = w[12:8]`, `h2 = w[17:13]` (see below; resets the serializer's frame state)
  - `0xA`: Checker debug override — `bypass |= w[0]`. Sticky until `rst_n`; shown in every status readback.

When `ui_in[7] == 0`, enabled lanes run cycle-for-cycle in lockstep with `clk` (and if `stream_en == 0`, the SPI bit counter stays reset at `0`).

### Load-time program checker (`PlumbVerifier`, commands `0x1`, `0x2`, `0x7`, `0xA`)

Each lane has a 21-bit checker register that watches the `0x1` writes to that lane's instruction
memory and decides, one word per write, whether the program is **safe**
(`Plumb.Spec.ProgramSafe`, decided by `Plumb.Spec.checkProgram`):

1. the program was written in order, from address 0 (a write to address 0 starts a new program);
2. it has 1 to 64 words, and none is a reserved encoding (`CODEC` command `0xF`, `WAITEVT` mode 3);
3. every `JMP`/`DJNZ` target is inside the program;
4. the last word is an unconditional `JMP` (`cond = 0`), so execution cannot fall off the end.

A lane running a safe program, from any PC inside it, on any inputs, keeps its PC inside the
program and never fetches a reserved word (`Plumb.Proofs.Verifier.safe_pc_in_bounds`).

**Policy (strict by default).** `0x2` can set `lane_en[k]` only if lane `k`'s program is verified
and its PC is inside the program; the other requested bits are dropped. Any `0x1` write to lane
`k` clears `lane_en[k]`, so a lane is never running while its program changes, and it must be
enabled again after the load. Soft reset (`0x6`) does not change the checker. The debug override
`0xA` (`w[0] = 1`) makes every lane enable-able; it is sticky until `rst_n` and every status
readback shows it (bit 6), so a host or test cannot hide that it was used. With the override off,
the chip only ever runs checked programs (`Plumb.Proofs.Verifier.chip_runs_only_checked`,
`rtl_runs_only_checked`).

**Status readback.** After `0x7` with `w[2] = 1`, `uo_out` in configuration mode shows the selected
lane's status `{verified, override, addr[5:0]}`. `addr` is the program's last address if verified;
otherwise the offending word: the first out-of-order or reserved write, else the jump with the
largest target (when it is past the end), else the last word (when it is not an unconditional
`JMP`; `63` for an empty lane).

Every shipped program passes (`make verify-asm` runs `checkProgram` on all of them).

### 10BASE-T transmit serializer (`PlumbEthTxStep`, command `0x9`)

A lane cannot toggle a pin every 2.5 cycles, so Ethernet at the 10BASE-T line rate goes through a
small hardware serializer. Lanes hand it bytes with the ordinary `HOST_TX rd` (the byte the host
readback also sees); there is no new instruction, and nothing flows back from the serializer into
a lane.

- **Bytes.** On a cycle where a lane in `src_mask` executes `HOST_TX`, its byte goes into a one-byte
  holding register (lowest lane wins a tie). The first byte starts a frame: the serializer sends
  the preamble and SFD (`55 55 55 55 55 55 55 D5`) and then the bytes, LSB first. The next byte
  must arrive while the current one is on the wire: in the window of one byte time (8 bits)
  before the serializer needs it; a byte that arrives while the holding register is full is
  dropped. At 10 Mbit/s and 50 MHz one byte every 40 cycles keeps it fed
  (`firmware/programs/eth_10m_serializer_tx.pasm`).
- **End of frame.** If the holding register is empty when a byte finishes, the frame ends: with
  `fcs = 1` the serializer appends the IEEE 802.3 FCS (CRC-32, reflected polynomial
  `0xEDB88320`, computed bit-serially over the bytes after the SFD), then sends TP_IDL (TX+ high
  for five half-bits), releases the pins and waits 96 bit times (the inter-frame gap) before it
  accepts a new frame.
- **Pins.** While a frame is on the wire (preamble to TP_IDL) the serializer drives logical outputs
  0 (TX+) and 1 (TX-, the complement) of lane `tx_lane`, with their output enables set, in place
  of that lane's own values; the output crossbar routes them to pads as usual. Otherwise the lane
  owns them, so normal link pulses (NLP) stay in lane firmware.
- **Timing.** A bit is Manchester-coded (first half `~b`, second half `b`): `h1` cycles, then `h2`
  cycles. At 50 MHz `h1 = 3, h2 = 2` is exactly 100 ns per bit (10 Mbit/s); every mid-bit edge is
  exactly periodic, and the bit-boundary edges sit 10 ns early (±5 ns about the ideal grid). At
  40 MHz `h1 = h2 = 2` is exact. `h1 = h2 = 25` at 50 MHz is 1 Mbit/s.
- **Reset.** Disabled at reset (`en = 0`), and then the chip's pins are exactly those without
  the serializer. Soft reset (`0x6`) clears the frame state but keeps the configuration. Like the
  lanes, the serializer is frozen while `ui_in[7] == 1`.
- **Data rate.** The host SPI stream delivers at most one `0x5` push per 64 cycles, slower than
  one byte per 40 cycles, so frames at line rate are produced by lane programs (bytes held in
  registers or computed), not streamed from the host.
