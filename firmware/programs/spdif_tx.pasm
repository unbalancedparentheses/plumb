; Plumb S/PDIF (IEC 60958, consumer) transmitter at the 50 MHz design clock.
; outPin[0] = biphase-mark line (TTL level; drive an optical TX or a 75 ohm coax interface).
;
; Timing: one unit interval (UI, half a time slot) = 12 cycles = 240 ns; a time slot (bit) =
; 480 ns; a frame (2 subframes x 32 slots) = 1,536 cycles = 30.72 us, so the sample rate is
; 32.552 kHz: +1.73 % from 32 kHz (IEC 60958-3 allows +/- 1000 ppm at level II; +1.73 % is
; only inside level III, the +/- 12.5 % variable-pitch range). 44.1 and 48 kHz need 8.9 and
; 8.1 cycles per UI; this program's per-bit bookkeeping needs 12.
;
; Subframe: preamble (4 slots: B, M or W), then 28 slots biphase mark: aux (4 bits), audio
; (20 bits, LSB first), V, U, C, P. Every slot starts with a transition; a 1 also has one in the
; middle. The line is at level 1 at every subframe boundary, so the preambles are the level
; patterns B = 00010111, M = 00011101, W = 00011011 (UI by UI), and P (even parity over slots
; 4..31) is the bit that brings the line back to 1: its second half is simply driven to 1.
; V = U = C = 0.
; Host protocol, per subframe, 4 bytes: the preamble pattern (0x17 B, 0x1D M, 0x1B W; the host
; chooses B every 192 frames), then the 24 bits aux + audio as 3 bytes, LSB first (16-bit audio
; s: 0x00, s & 0xFF, s >> 8). Stream them (streaming mode): the subframe takes 768 cycles, the
; 4 pushes 256. When no preamble byte is queued at a subframe boundary the line stops at 1.
; Registers: r0 = preamble pattern / data bits with a 1 above them, r1 = count,
; r2 = 0x10 | line level (written with WRITE_PINS: pin 0 driven), r3 = 1 (toggle mask).

        SETPIN  0x1, 0x1            ;  0 line at 1 (set before enabling)
        SETOE   0x1, 0x1            ;  1
        LDI     r2, 0x11            ;  2 shadow: oe0 = 1, level 1
        LDI     r3, 1               ;  3
sp_idle:
        HOST_RX r0                  ;  4 preamble pattern starts a subframe
        JC      sp_go               ;  5
        JMP     sp_idle             ;  6
sp_go:
        LDI     r1, 7               ;  7
; Preamble: UI k at t = 12 k, level = bit 7 - k of the pattern.
sp_pre:
        NOP     0                   ;  8 t-1
        OUTBIT  r0, 0, 9, 0, 1      ;  9 t: UI, then 9 cycles
        DJNZ    r1, sp_pre          ; 10 t+10
        NOP     0                   ; 11 t+11
        OUTBIT  r0, 0, 0, 0, 1      ; 12 T: 8th UI (level 1)
        HOST_RX r0                  ; 13 T+1: audio byte 0
        SETC    1                   ; 14 T+2
        SHRC    r0                  ; 15 T+3: carry <- bit 0, a 1 above the rest
        LDI     r1, 4               ; 16 T+4: bytes 1, 2, then V U C, then P
        NOP     4                   ; 17 T+5..T+9
        JMP     sp_cell             ; 18 T+10 -> first slot at T+12

; Slot: t=0 first half (always a transition), t=12 second half (a transition for a 1).
; Carry = the bit on entry; the next slot starts at t=24.
sp_cell:
        XOR     r2, r3              ; 19 t=-1
        WRITE_PINS r2               ; 20 t=0
        JC      sp_one              ; 21 t=1
        NOP     8                   ; 22 t=2..10
        JMP     sp_mid              ; 23 t=11
sp_one:
        NOP     8                   ; 24 t=2..10
        XOR     r2, r3              ; 25 t=11
sp_mid:
        WRITE_PINS r2               ; 26 t=12
        SHR     r0                  ; 27 t=13: carry <- next bit
        JNZ     r0, sp_keep         ; 28 t=14
        DEC     r1                  ; 29 t=15: that was the marker: byte done
        JZ      r1, sp_par          ; 30 t=16
        CMPEQ   r1, r3              ; 31 t=17
        JC      sp_vuc              ; 32 t=18
        HOST_RX r0                  ; 33 t=19: next audio byte
        SETC    1                   ; 34 t=20
        SHRC    r0                  ; 35 t=21
        JMP     sp_cell             ; 36 t=22 -> next slot at 24
sp_keep:
        NOP     6                   ; 37 t=15..21
        JMP     sp_cell             ; 38 t=22
sp_vuc:
        SETC    0                   ; 39 t=19: V = 0
        LDI     r0, 0x04            ; 40 t=20: U = 0, C = 0, then the marker
        NOP     0                   ; 41 t=21
        JMP     sp_cell             ; 42 t=22
sp_par:
        NOP     5                   ; 43 t=17..22
        XOR     r2, r3              ; 44 t=23
        WRITE_PINS r2               ; 45 t=24: P, first half
        NOP     9                   ; 46 t=25..34
        LDI     r2, 0x11            ; 47 t=35
        WRITE_PINS r2               ; 48 t=36: P, second half: back to 1 (even parity)
        HOST_RX r0                  ; 49 t=37: next preamble
        JC      sp_next             ; 50 t=38
        JMP     sp_idle             ; 51 t=39: none: the line stays at 1
sp_next:
        LDI     r1, 7               ; 52 t=39
        NOP     5                   ; 53 t=40..45
        JMP     sp_pre              ; 54 t=46 -> preamble UI 0 at t=48
