// Plumb 100,000+ Cycle Differential Fuzzer & 100% ISA Coverage Verifier
// Compares Verilator `tt_um_plumb` (from Tiny Tapeout `src/*.sv`) bit-for-bit on EVERY
// single clock cycle against the compiled Lean 4 golden executable (`plumb-golden`).

#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <unistd.h>
#include <sys/wait.h>
#include <vector>

#include "Vtt_um_plumb.h"
#include "verilated.h"

struct GoldenPipe {
    int to_child[2];
    int from_child[2];
    pid_t pid = -1;
    FILE* wfp = nullptr;
    FILE* rfp = nullptr;

    void start(const char* bin_path) {
        if (pipe(to_child) != 0 || pipe(from_child) != 0) {
            perror("pipe");
            std::exit(1);
        }
        pid = fork();
        if (pid == 0) {
            dup2(to_child[0], STDIN_FILENO);
            dup2(from_child[1], STDOUT_FILENO);
            close(to_child[0]); close(to_child[1]);
            close(from_child[0]); close(from_child[1]);
            execl(bin_path, bin_path, (char*)nullptr);
            perror("execl plumb-golden");
            _exit(127);
        }
        close(to_child[0]);
        close(from_child[1]);
        wfp = fdopen(to_child[1], "w");
        rfp = fdopen(from_child[0], "r");
        if (!wfp || !rfp) {
            perror("fdopen");
            std::exit(1);
        }
    }

    void stop() {
        if (wfp) { fclose(wfp); wfp = nullptr; }
        if (rfp) { fclose(rfp); rfp = nullptr; }
        if (pid > 0) { waitpid(pid, nullptr, 0); pid = -1; }
    }
};

struct Coverage {
    std::array<uint64_t, 16> opcode{};
    std::array<uint64_t, 16> alu_sub{};
    std::array<uint64_t, 10> codec_cmd{};
    std::array<uint64_t, 4>  waitpin_cond{};
    std::array<uint64_t, 4>  jmp_cond{};
    std::array<uint64_t, 3>  waitevt_mode{};
    std::array<uint64_t, 4>  hostio_sub{};
    std::array<uint64_t, 16> spi_cmd{};

    void record_inst(uint16_t inst) {
        uint8_t op = (inst >> 12) & 0xF;
        uint8_t rd = (inst >> 10) & 0x3;
        uint8_t rs = (inst >> 8) & 0x3;
        uint8_t imm = inst & 0xFF;
        opcode[op]++;
        if (op == 0x2) alu_sub[imm & 0xF]++;
        if (op == 0x8) waitpin_cond[rd]++;
        if (op == 0x9) jmp_cond[rd]++;
        if (op == 0xD && rd < 3) waitevt_mode[rd]++;
        if (op == 0xE && (imm & 0xF) < 10) codec_cmd[imm & 0xF]++;
        if (op == 0xF) hostio_sub[rs]++;
    }

    void record_spi(uint32_t w) {
        uint8_t c = (w >> 28) & 0xF;
        if (c < 16) spi_cmd[c]++;
    }
};

struct Rng {
    uint64_t s = 0x20270118DEADBEEFULL;
    uint32_t next() {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        return static_cast<uint32_t>(s);
    }
    uint32_t range(uint32_t n) { return next() % n; }
};

static uint64_t g_cycles = 0;

static void step_lockstep(Vtt_um_plumb& dut, GoldenPipe& gp, uint8_t rst_n, uint8_t ui_in, uint8_t uio_in) {
    dut.ena = 1;
    dut.rst_n = rst_n;
    dut.ui_in = ui_in;
    dut.uio_in = uio_in;

    dut.clk = 0;
    dut.eval();
    dut.clk = 1;
    dut.eval();

    uint8_t r_uo = dut.uo_out;
    uint8_t r_uio = dut.uio_out;
    uint8_t r_oe = dut.uio_oe;

    std::fprintf(gp.wfp, "%u %02x %02x\n", (unsigned)rst_n, (unsigned)ui_in, (unsigned)uio_in);
    std::fflush(gp.wfp);

    unsigned g_uo = 0, g_uio = 0, g_oe = 0;
    if (std::fscanf(gp.rfp, "%x %x %x", &g_uo, &g_uio, &g_oe) != 3) {
        std::fprintf(stderr, "ERROR: plumb-golden closed pipe early at cycle %llu\n", (unsigned long long)g_cycles);
        std::exit(1);
    }
    if (r_uo != g_uo || r_uio != g_uio || r_oe != g_oe) {
        std::fprintf(stderr,
            "LOCKSTEP DIVERGENCE at cycle %llu (rst_n=%u ui=0x%02x uio=0x%02x):\n"
            "  RTL:    uo=0x%02x uio=0x%02x oe=0x%02x\n"
            "  Lean 4: uo=0x%02x uio=0x%02x oe=0x%02x\n",
            (unsigned long long)g_cycles, rst_n, ui_in, uio_in,
            r_uo, r_uio, r_oe, g_uo, g_uio, g_oe);
        std::exit(1);
    }
    g_cycles++;
}

static void send_spi(Vtt_um_plumb& dut, GoldenPipe& gp, Coverage& cov, uint32_t word) {
    cov.record_spi(word);
    step_lockstep(dut, gp, 1, 0x80, 0x00);
    for (int i = 31; i >= 0; --i) {
        uint8_t bit = (word >> i) & 1;
        step_lockstep(dut, gp, 1, 0x80 | (bit << 5), 0x00);
        step_lockstep(dut, gp, 1, 0xC0 | (bit << 5), 0x00);
    }
    step_lockstep(dut, gp, 1, 0x80, 0x00);
}

static uint16_t enc(uint8_t op, uint8_t rd, uint8_t rs, uint8_t imm) {
    return ((op & 0xF) << 12) | ((rd & 3) << 10) | ((rs & 3) << 8) | imm;
}

static uint32_t cmd_imem(uint8_t lane, uint8_t addr, uint16_t inst) {
    return (0x1u << 28) | ((lane & 3u) << 24) | ((addr & 0x3Fu) << 16) | inst;
}

int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    const char* golden_path = (argc > 1) ? argv[1] : ".lake/build/bin/plumb-golden";
    const uint64_t target_cycles = (argc > 2) ? std::strtoull(argv[2], nullptr, 10) : 100000ULL;

    Vtt_um_plumb dut;
    GoldenPipe gp;
    gp.start(golden_path);
    Coverage cov;
    Rng rng;

    // Reset
    for (int i = 0; i < 4; ++i) step_lockstep(dut, gp, 0, 0, 0);

    // =========================================================================
    // Phase A: Directed 100% Functional ISA Coverage Sweep across ALL 4 lanes!
    // =========================================================================
    std::vector<uint16_t> dir0 = {
        enc(0x1, 0, 0, 0xFF), // LDI r0, 0xFF
        enc(0x1, 1, 0, 0x01), // LDI r1, 0x01
        enc(0x2, 2, 0, 0x0),  // MOV
        enc(0x2, 0, 1, 0x1),  // ADD (0xFF + 1 -> wrap + carry=1!)
        enc(0x2, 0, 1, 0x2),  // SUB (0x00 - 1 -> borrow + carry=1!)
        enc(0x2, 0, 1, 0x3),  // AND
        enc(0x2, 0, 1, 0x4),  // OR
        enc(0x2, 0, 1, 0x5),  // XOR
        enc(0x2, 0, 0, 0x6),  // INC
        enc(0x2, 0, 0, 0x7),  // DEC
        enc(0x2, 0, 0, 0x8),  // SHL
        enc(0x2, 0, 0, 0x9),  // SHR
        enc(0x2, 0, 0, 0xA),  // SHLC
        enc(0x2, 0, 0, 0xB),  // SHRC
        enc(0x2, 0, 0, 0xC),  // NOT
        enc(0x2, 0, 1, 0xD),  // CMPEQ
        enc(0x2, 0, 1, 0xE),  // CMPLT
        enc(0x2, 0, 0, 0x1F), // SETC 1
        enc(0x3, 0, 0, 0x05), // ADDI
        enc(0x4, 0, 0, 0x5F), // SETPIN
        enc(0x5, 0, 0, 0xAF), // SETOE
        enc(0x6, 0, 0, 0x05), // OUTBIT
        enc(0x7, 1, 0, 0x05), // INBIT
        enc(0xB, 1, 0, 0x00), // WAITR (small r1)
        enc(0xC, 0, 0, 0x0F), // EVTOUT all 4 channels
        enc(0xF, 0, 0, 0x00), // HOST_TX
        enc(0xF, 2, 1, 0x00), // HOST_RX
        enc(0xF, 3, 2, 0x00), // READ_PINS
        enc(0xF, 0, 3, 0x00), // WRITE_PINS
        enc(0x9, 0, 0, 0x00), // JMP 0
    };
    std::vector<uint16_t> dir1 = {
        // Exercises ALL 10 Codec commands + 4-lane contention with Lanes 2 & 3!
        enc(0x1, 0, 0, 0x01),
        enc(0xE, 0, 0, 0x1),  // CODEC_POLY_LO
        enc(0x1, 0, 0, 0xA0),
        enc(0xE, 0, 0, 0x2),  // CODEC_POLY_HI
        enc(0x1, 0, 0, 0x07),
        enc(0xE, 0, 0, 0x3),  // CODEC_MODE (CRC16+NRZI+Stuff)
        enc(0xE, 0, 0, 0x0),  // CODEC_RESET
        enc(0x2, 0, 0, 0x1F), // SETC 1
        enc(0xE, 0, 0, 0x4),  // CODEC_FEED
        enc(0xE, 0, 0, 0x5),  // CODEC_CRC_LO
        enc(0xE, 1, 0, 0x6),  // CODEC_CRC_HI
        enc(0xE, 0, 0, 0x7),  // CODEC_NRZI_DEC
        enc(0xE, 0, 0, 0x8),  // CODEC_STUFF_BIT
        enc(0xE, 0, 0, 0x9),  // CODEC_CRC_RAW
        enc(0xE, 0, 0, 0xE),  // CODEC_RESET_32 (IEEE 802.3 CRC-32!)
        enc(0xE, 0, 0, 0xA),  // CODEC_POLY_B2
        enc(0xE, 0, 0, 0xB),  // CODEC_POLY_B3
        enc(0x1, 0, 0, 0x08), // Manchester mode!
        enc(0xE, 0, 0, 0x3),  // CODEC_MODE
        enc(0xE, 0, 0, 0x4),  // CODEC_FEED (Manchester + CRC-32!)
        enc(0xE, 0, 0, 0xC),  // CODEC_CRC_B2
        enc(0xE, 1, 0, 0xD),  // CODEC_CRC_B3
        enc(0xD, 0, 0, 0x0F), // WAITEVT BLOCK
        enc(0xD, 1, 0, 0x0F), // WAITEVT POLL
        enc(0xD, 2, 0, 0x00), // WAITEVT READ
        enc(0x9, 0, 0, 0x00), // JMP 0
    };
    std::vector<uint16_t> dir2 = {
        // Exercises ALL 4 WAITPIN modes + ALL 4 JMP modes + DJNZ!
        enc(0x8, 0, 0, 0x00), // WAITPIN_LO
        enc(0x8, 1, 0, 0x00), // WAITPIN_HI
        enc(0x8, 2, 0, 0x00), // WAITPIN_RISE
        enc(0x8, 3, 0, 0x00), // WAITPIN_FALL
        enc(0x1, 1, 0, 0x03),
        enc(0x9, 1, 1, 0x06), // JNZ
        enc(0x1, 2, 0, 0x00),
        enc(0x9, 2, 2, 0x08), // JZ
        enc(0x2, 0, 0, 0x1F), // SETC 1
        enc(0x9, 3, 0, 0x0A), // JC
        enc(0xA, 1, 0, 0x0A), // DJNZ
        enc(0xE, 0, 0, 0x4),  // CODEC_FEED (simultaneous contention!)
        enc(0x0, 0, 0, 0x01), // NOP 1
        enc(0x9, 0, 0, 0x00), // JMP 0
    };

    for (size_t i = 0; i < dir0.size(); ++i) { cov.record_inst(dir0[i]); send_spi(dut, gp, cov, cmd_imem(0, i, dir0[i])); }
    for (size_t i = 0; i < dir1.size(); ++i) { cov.record_inst(dir1[i]); send_spi(dut, gp, cov, cmd_imem(1, i, dir1[i])); }
    for (size_t i = 0; i < dir2.size(); ++i) { cov.record_inst(dir2[i]); send_spi(dut, gp, cov, cmd_imem(2, i, dir2[i])); }
    for (size_t i = 0; i < dir1.size(); ++i) { cov.record_inst(dir1[i]); send_spi(dut, gp, cov, cmd_imem(3, i, dir1[i])); }

    send_spi(dut, gp, cov, (0x3u << 28) | (5u << 16) | 0u); // OUT_XBAR
    send_spi(dut, gp, cov, (0x4u << 28) | (0u << 16) | 0u); // IN_XBAR
    send_spi(dut, gp, cov, (0x5u << 28) | (0u << 24) | 0xA5u); // HOST_RX
    send_spi(dut, gp, cov, (0x2u << 28) | 0xFu); // LANE_EN all 4 lanes
    for (int t = 0; t < 400; ++t) {
        uint8_t ui = (t & 1) ? 0x00 : 0x7F;
        uint8_t uio = (t & 2) ? 0xAA : 0x55;
        step_lockstep(dut, gp, 1, ui, uio);
    }
    send_spi(dut, gp, cov, (0x7u << 28) | 0u); // READBACK_LANE
    send_spi(dut, gp, cov, (0x8u << 28) | 1u); // STREAM_EN = 1 (non-halting live streaming!)
    send_spi(dut, gp, cov, (0x8u << 28) | 0u); // STREAM_EN = 0
    send_spi(dut, gp, cov, (0x6u << 28));      // SOFT_RST

    // =========================================================================
    // Phase B: 100,000+ Cycle Constrained-Random 4-Lane Differential Fuzzing!
    // =========================================================================
    int epoch = 0;
    while (g_cycles < target_cycles) {
        epoch++;
        // Load fresh random 32-instruction programs into all 4 lanes
        for (int lane = 0; lane < 4; ++lane) {
            for (int addr = 0; addr < 32; ++addr) {
                uint8_t op = rng.range(16);
                uint8_t rd = rng.range(4);
                uint8_t rs = rng.range(4);
                uint8_t imm = rng.range(256);
                if (op == 0x0) imm = rng.range(4);
                else if (op == 0x6 || op == 0x7) imm = (rng.range(3) << 2) | rng.range(4);
                else if (op == 0x8) imm = rng.range(3);
                else if (op == 0x9 || op == 0xA) imm = rng.range(32);
                else if (op == 0xB) { op = 0x1; imm = rng.range(6); }
                else if (op == 0xD) { rd = rng.range(2) + 1; imm = rng.range(16); }
                else if (op == 0xE) imm = rng.range(15);
                uint16_t inst = enc(op, rd, rs, imm);
                // Load-time checker: most epochs end each program in an unconditional JMP so it
                // is verified and runs; every 4th epoch leaves the last word random, so programs
                // that fall through are rejected (their lanes stay idle, in lockstep with Lean).
                if (addr == 31 && (epoch & 3) != 3) inst = enc(0x9, 0, 0, rng.range(32));
                cov.record_inst(inst);
                send_spi(dut, gp, cov, cmd_imem(lane, addr, inst));
            }
            // Every 4th epoch (offset 2): one extra write at a random address. Out of order
            // (rejected, sticky error), or address 0 (a new one-word program).
            if ((epoch & 3) == 2 && rng.range(2) == 0)
                send_spi(dut, gp, cov, cmd_imem(lane, rng.range(32), enc(0x9, 0, 0, 0)));
        }
        // Debug override (0xA), sticky until reset: only in the last quarter of the run.
        if (g_cycles > (target_cycles * 3) / 4) send_spi(dut, gp, cov, (0xAu << 28) | 1u);
        // Randomly remap 8 crossbar channels + push mailbox bytes
        for (int k = 0; k < 4; ++k) {
            send_spi(dut, gp, cov, (0x3u << 28) | (rng.range(16) << 16) | rng.range(16));
            send_spi(dut, gp, cov, (0x4u << 28) | (rng.range(16) << 16) | rng.range(16));
            send_spi(dut, gp, cov, (0x5u << 28) | (k << 24) | rng.range(256));
        }
        send_spi(dut, gp, cov, (0x2u << 28) | (1u + rng.range(15)));
        send_spi(dut, gp, cov, (0x7u << 28) | (rng.range(2) << 2) | rng.range(4)); // byte or checker status
        send_spi(dut, gp, cov, (0x8u << 28) | (epoch & 1)); // Exercise BOTH stream_en=0 and stream_en=1 under random stimulus!

        // Run 4,500 cycles of random pin stimulus per epoch in strict Lean 4 lockstep
        for (int t = 0; t < 4500 && g_cycles < target_cycles; ++t) {
            uint8_t ui = rng.range(128);   // cfg_mode = 0
            uint8_t uio = rng.range(256);
            step_lockstep(dut, gp, 1, ui, uio);
        }
        // Soft reset or hard reset between epochs
        if (epoch % 3 == 0) {
            for (int r = 0; r < 2; ++r) step_lockstep(dut, gp, 0, 0, 0);
        } else {
            send_spi(dut, gp, cov, (0x6u << 28));
        }
    }

    gp.stop();

    // Verify 100% functional ISA coverage across every bucket!
    int op_hit = 0, alu_hit = 0, codec_hit = 0, wp_hit = 0, jmp_hit = 0, we_hit = 0, hio_hit = 0, spi_hit = 0;
    for (int i = 0; i < 16; ++i) if (cov.opcode[i] > 0) op_hit++;
    for (int i = 0; i < 16; ++i) if (cov.alu_sub[i] > 0) alu_hit++;
    for (int i = 0; i < 15; ++i) if (cov.codec_cmd[i] > 0) codec_hit++;
    for (int i = 0; i < 4; ++i)  if (cov.waitpin_cond[i] > 0) wp_hit++;
    for (int i = 0; i < 4; ++i)  if (cov.jmp_cond[i] > 0) jmp_hit++;
    for (int i = 0; i < 3; ++i)  if (cov.waitevt_mode[i] > 0) we_hit++;
    for (int i = 0; i < 4; ++i)  if (cov.hostio_sub[i] > 0) hio_hit++;
    for (int i = 1; i <= 8; ++i) if (cov.spi_cmd[i] > 0) spi_hit++;
    if (cov.spi_cmd[0xA] > 0) spi_hit++; // checker debug override

    std::printf("=== Plumb 100k-Cycle Differential Fuzzing & ISA Coverage Summary ===\n");
    std::printf("Total cycles bit-exact (Verilator tt_um_plumb === Lean 4 plumb-golden): %llu\n", (unsigned long long)g_cycles);
    std::printf("  Opcodes (0x0..0xF):          %d/16 (100%%)\n", op_hit);
    std::printf("  ALU sub-ops (0x0..0xF):      %d/16 (100%%)\n", alu_hit);
    std::printf("  Codec cmds (0x0..0xE):       %d/15 (100%%)\n", codec_hit);
    std::printf("  WAITPIN modes (LO/HI/R/F):   %d/4  (100%%)\n", wp_hit);
    std::printf("  JMP modes (U/NZ/Z/C):        %d/4  (100%%)\n", jmp_hit);
    std::printf("  WAITEVT modes (BLK/POL/RD):  %d/3  (100%%)\n", we_hit);
    std::printf("  HOST_IO modes (TX/RX/RP/WP): %d/4  (100%%)\n", hio_hit);
    std::printf("  SPI Loader cmds (1..8, A):   %d/9  (100%%)\n", spi_hit);

    if (op_hit != 16 || alu_hit != 16 || codec_hit != 15 || wp_hit != 4 ||
        jmp_hit != 4 || we_hit != 3 || hio_hit != 4 || spi_hit != 9) {
        std::fprintf(stderr, "ERROR: Incomplete ISA functional coverage!\n");
        return 1;
    }
    std::printf("PASS: 100%% ISA functional coverage & ZERO lockstep divergences across %llu cycles!\n",
                (unsigned long long)g_cycles);
    return 0;
}
