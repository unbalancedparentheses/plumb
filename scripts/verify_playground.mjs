#!/usr/bin/env node
/**
 * Bit-Exact Differential Verification of Plumb Studio Browser Playground JS Engine
 * against the compiled Lean 4 Golden Model (`plumb-golden`).
 *
 * Extracts the exact JS simulator + assembler from `docs/playground/index.html`,
 * runs 10BASE-T Ethernet (29,050 cycles), Low-Speed USB 1.1 HID (0xFF bit-stuff),
 * MitM Fault Injection, and 4-Lane Kitchen Sink, and asserts 0 pin mismatches across
 * EVERY single clock cycle against `plumb-golden`!
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync, spawn } from 'node:child_process';
import vm from 'node:vm';

const ROOT = path.resolve(path.dirname(new URL(import.meta.url).pathname), '..');
const HTML_PATH = path.join(ROOT, 'docs/playground/index.html');
const GOLDEN_BIN = path.join(ROOT, '.lake/build/bin/plumb-golden');

const html = fs.readFileSync(HTML_PATH, 'utf8');
const m = html.match(/\/\* PLUMB_ENGINE_START \*\/([\s\S]*?)\/\* PLUMB_ENGINE_END \*\//);
if (!m) throw new Error('Could not extract PLUMB_ENGINE block from docs/playground/index.html');

const ctx = { Uint16Array, console, Math, Number, Boolean, Object };
vm.createContext(ctx);
vm.runInContext(m[1] + `
  globalThis._exports = { assemblePASM, makeChip, chipOutputs, stepChip, applyHostCmd };
`, ctx);
const { assemblePASM, makeChip, chipOutputs, stepChip } = ctx._exports;

// The demos embed their own copies of the lane programs. Those that stand for a shipped program
// must assemble to exactly its words, so Plumb Studio shows what ships.
{
  const d = html.match(/const DEMOS = (\{[\s\S]*?\n\});\n/);
  if (!d) throw new Error('Could not extract DEMOS from docs/playground/index.html');
  vm.runInContext(`globalThis._demos = ${d[1]};`, ctx);
  const shipped = [
    ['ws2812', 0, 'ws2812_tx.pasm'], ['onewire', 2, 'onewire_master.pasm'], ['can20', 2, 'can_20_tx.pasm'],
    ['kitchen', 2, 'i2c_master.pasm'], ['kitchen', 3, 'ws2812_tx.pasm'],
    ['eth10m', 0, 'eth_10m_serializer_tx.pasm'],
  ];
  for (const [key, lane, file] of shipped) {
    const want = assemblePASM(fs.readFileSync(path.join(ROOT, 'firmware/programs', file), 'utf8'));
    const got = assemblePASM(ctx._demos[key].code[lane]);
    if (want.length !== got.length || want.some((w, i) => w !== got[i])) {
      throw new Error(`playground demo '${key}' lane ${lane} is not firmware/programs/${file}`);
    }
    console.log(`PASS [demo '${key}' lane ${lane}]: embedded program == firmware/programs/${file} (${want.length} words)`);
  }
}

function spiWordCycles(word) {
  const out = [];
  for (let b = 31; b >= 0; b--) {
    const mosi = (word >>> b) & 1;
    const base = 0x80 | (mosi << 5);
    out.push(base);        // SCLK=0
    out.push(base | 0x40); // SCLK=1 (rising edge)
  }
  out.push(0x80);
  return out;
}

function cmdImem(lane, addr, inst) { return (((1 << 28) | ((lane & 3) << 24) | ((addr & 0x3F) << 16) | (inst & 0xFFFF)) >>> 0); }
function cmdLaneEn(mask) { return (((2 << 28) | (mask & 0xF)) >>> 0); }
function cmdHostRx(lane, byte) { return (((5 << 28) | ((lane & 3) << 24) | (byte & 0xFF)) >>> 0); }
function cmdStreamEn(en) { return (((8 << 28) | (en ? 1 : 0)) >>> 0); }
function cmdOutXbar(phys, src) { return (((3 << 28) | ((phys & 0xF) << 16) | (src & 0xF)) >>> 0); }
function cmdEthTx(en, fcs, srcMask, ovLane, h1, h2) {
  return (((9 << 28) | (en ? 1 : 0) | ((fcs ? 1 : 0) << 1) | ((srcMask & 0xF) << 2) | ((ovLane & 3) << 6)
    | ((h1 & 31) << 8) | ((h2 & 31) << 13)) >>> 0);
}

function streamSpiCycles(word) {
  const out = [];
  for (let b = 31; b >= 0; b--) {
    const mosi = (word >>> b) & 1;
    out.push(mosi << 5);
    out.push(0x40 | (mosi << 5));
  }
  return out;
}

async function checkScenario(name, laneFiles, laneEnMask, hostRxList, cycles, loopbackFn = null, streamEn = false, streamSchedule = null, extraCmds = []) {
  // Build stimulus trace through SPI loader + run cycles
  const cmds = [];
  for (let lane = 0; lane < 4; lane++) {
    if (!laneFiles[lane]) continue;
    const src = fs.readFileSync(path.join(ROOT, laneFiles[lane]), 'utf8');
    const words = assemblePASM(src);
    for (let a = 0; a < words.length; a++) cmds.push(cmdImem(lane, a, words[a]));
  }
  for (const [lane, val] of hostRxList) {
    cmds.push(cmdHostRx(lane, val));
  }
  if (streamEn) cmds.push(cmdStreamEn(true));
  cmds.push(...extraCmds);
  cmds.push(cmdLaneEn(laneEnMask));

  const chip = makeChip();
  const lines = [];
  const jsOuts = [];

  const pushCycle = (rstN, ui, uio) => {
    lines.push(`${rstN} ${ui.toString(16).padStart(2,'0')} ${uio.toString(16).padStart(2,'0')}`);
    stepChip(chip, rstN, ui, uio);
    const cfgMode = (ui >>> 7) & 1;
    const o = chipOutputs(chip, cfgMode);
    jsOuts.push(`${o.uoOut.toString(16).padStart(2,'0')} ${o.uioOut.toString(16).padStart(2,'0')} ${o.uioOe.toString(16).padStart(2,'0')}`);
  };

  for (let i = 0; i < 3; i++) pushCycle(0, 0, 0);
  for (const w of cmds) {
    for (const ui of spiWordCycles(w)) pushCycle(1, ui, 0);
  }
  const streamUi = new Uint8Array(cycles);
  if (streamSchedule) {
    for (const { start, lane, byteVal } of streamSchedule) {
      const seq = streamSpiCycles(cmdHostRx(lane, byteVal));
      for (let j = 0; j < seq.length && start + j < cycles; j++) streamUi[start + j] = seq[j];
    }
  }
  for (let c = 0; c < cycles; c++) {
    const prevOut = chipOutputs(chip, 0);
    const ext = loopbackFn ? loopbackFn(prevOut) : { ui: streamUi[c], uio: 0 };
    pushCycle(1, ext.ui, ext.uio);
  }

  const goldenRaw = execFileSync(GOLDEN_BIN, [], {
    input: lines.join('\n') + '\n',
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024
  }).trim().split(/\r?\n/);

  if (goldenRaw.length !== jsOuts.length) {
    throw new Error(`${name}: line count mismatch (${goldenRaw.length} vs ${jsOuts.length})`);
  }
  for (let i = 0; i < jsOuts.length; i++) {
    if (goldenRaw[i].trim() !== jsOuts[i]) {
      throw new Error(`${name}: divergence at total cycle ${i}: golden='${goldenRaw[i].trim()}' vs js='${jsOuts[i]}'`);
    }
  }
  console.log(`PASS [${name}]: ${jsOuts.length.toLocaleString()} cycles (incl. SPI load + ${cycles.toLocaleString()} run cycles) — 0 divergences vs Lean 4 plumb-golden!`);
}

// 1. Live-Streaming Non-Halting 10BASE-T Ethernet NIC ("JANE STREET!")
const dynFrame60 = Array.from({ length: 60 }, (_, i) => (i < 6 ? 0xFF : ((i * 37 + 13) & 0xFF)));
await checkScenario(
  'Live-Stream 10BASE-T Ethernet NIC (stream_en=1)',
  [null, null, 'firmware/programs/eth_10baset_stream_tx.pasm', 'firmware/programs/eth_10baset_stream_fcs.pasm'],
  0xC,
  [[2, dynFrame60[0]], [2, dynFrame60[1]], [2, dynFrame60[2]]],
  29500,
  null,
  true,
  dynFrame60.slice(3).map((byteVal, idx) => ({ start: 3400 + idx * 400, lane: 2, byteVal }))
);

// 2. ISO 11898 CAN 2.0A frame at 500 kbit/s (stream_en=1): N = 42 stuffed-region bits, then
//    ID 0x7C1, DLC 1, data 0x00 and CRC-15 packed MSB first (can_20_tx.pasm host protocol)
await checkScenario(
  'ISO 11898 CAN 2.0A Open-Drain Frame (stream_en=1)',
  [null, null, 'firmware/programs/can_20_tx.pasm', null],
  0x4,
  [[2, 0x2A], [2, 0x7C], [2, 0x10], [2, 0x20]],
  7800,
  null,
  true,
  [{ start: 200, lane: 2, byteVal: 0x15 }, { start: 1100, lane: 2, byteVal: 0x0E }, { start: 2000, lane: 2, byteVal: 0x40 }]
);

await checkScenario(
  '10BASE-T Ethernet UDP ("PLUMB!")',
  ['firmware/programs/eth_10baset_s0.pasm', 'firmware/programs/eth_10baset_s1.pasm',
   'firmware/programs/eth_10baset_tx.pasm', 'firmware/programs/eth_10baset_fcs.pasm'],
  0xF, [], 29050
);

await checkScenario(
  'Low-Speed USB 1.1 HID (0xFF Bit-Stuff + CRC16)',
  [null, null, 'firmware/programs/usb_ls_hid.pasm', null],
  0x4, [[2, 0xFF]], 220
);

await checkScenario(
  'MitM Fault Injection (UART TX -> RX -> Event Xbar -> Glitch)',
  ['firmware/programs/uart_tx.pasm', 'firmware/programs/uart_rx.pasm',
   'firmware/programs/mitm_injector.pasm', null],
  0x7, [[0, 0x5A]], 150,
  out => ({ ui: (out.uoOut & 1) << 4, uio: 0 })
);

await checkScenario(
  'Dallas 1-Wire Master, standard speed (bus pulled up)',
  [null, null, 'firmware/programs/onewire_master.pasm', null],
  0x4, [[2, 0xCC]], 110000,
  () => ({ ui: 0, uio: 0x01 })
);

await checkScenario(
  'WS2812B, datasheet timing',
  ['firmware/programs/ws2812_tx.pasm', null, null, null],
  0x1, [[0, 0xA6], [0, 0x13], [0, 0xF0]], 17000
);

await checkScenario(
  '4-Lane Kitchen Sink (UART + SPI + I2C + WS2812B)',
  ['firmware/programs/uart_tx.pasm', 'firmware/programs/spi_master.pasm',
   'firmware/programs/i2c_master.pasm', 'firmware/programs/ws2812_tx.pasm'],
  0xF, [[0, 0x55], [1, 0xC3], [2, 0xA6], [3, 0xB4]], 6000
);

await checkScenario(
  '10BASE-T at 10 Mbit/s through the hardware serializer (cmd 0x9)',
  ['firmware/programs/eth_10m_serializer_tx.pasm', null, null, null],
  0x1, [], 3600, null, false, null,
  [cmdOutXbar(8, 0), cmdOutXbar(9, 1), cmdEthTx(true, true, 0b0001, 0, 3, 2)]
);

// The same program with lane 2's pins, half-bits 2/2 (exact 10 Mbit/s at a 40 MHz clock) and no
// FCS. A byte now lasts 32 cycles, so the 40-cycle feed falls behind and the frame ends early:
// covers tx_lane, h1 = h2, fcs = 0 and the end-of-frame path.
await checkScenario(
  'Hardware serializer, lane 2 pins, h1 = h2 = 2, no FCS',
  ['firmware/programs/eth_10m_serializer_tx.pasm', null, null, null],
  0x1, [], 3600, null, false, null,
  [cmdOutXbar(8, 8), cmdOutXbar(9, 9), cmdEthTx(true, false, 0b0001, 2, 2, 2)]
);

// On-chip load-time checker. Lane 1: JMP past the end. Lane 2: reserved CODEC 0xF. Lane 3: falls
// off the end. Each lane's status byte is read back (0x7 with w[2] = 1) in configuration mode, then
// all four lanes are enabled: in strict mode only lane 0 (uart_tx) runs.
function cmdReadStatus(lane) { return (((7 << 28) | (1 << 2) | (lane & 3)) >>> 0); }
const badLoads = [
  ...assemblePASM('SETOE 1, 1\nSETPIN 1, 1\nJMP 9').map((w, a) => cmdImem(1, a, w)),
  ...[assemblePASM('SETOE 15, 15')[0], 0xE00F, 0x9000].map((w, a) => cmdImem(2, a, w)),
  ...assemblePASM('SETOE 15, 15\nSETPIN 15, 15').map((w, a) => cmdImem(3, a, w)),
  cmdReadStatus(0), cmdReadStatus(1), cmdReadStatus(2), cmdReadStatus(3),
];
await checkScenario(
  'Load-time checker, strict: 3 rejected programs stay idle, status readback',
  ['firmware/programs/uart_tx.pasm', null, null, null],
  0xF, [[0, 0x5A]], 1500, null, false, null, badLoads
);
await checkScenario(
  'Load-time checker, debug override (cmd 0xA) lets the rejected programs run',
  ['firmware/programs/uart_tx.pasm', null, null, null],
  0xF, [[0, 0x5A]], 1500, null, false, null,
  [...badLoads, ((0xA << 28) | 1) >>> 0, cmdReadStatus(3)]
);

console.log('ALL 12 BROWSER PLAYGROUND SCENARIOS (incl. LIVE-STREAM 10BASE-T, CAN 2.0A, THE 10 Mbit/s SERIALIZER AND THE LOAD-TIME CHECKER) MATCH LEAN 4 GOLDEN MODEL BIT-FOR-BIT!');
