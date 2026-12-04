; Plumb I2S transmitter (Philips I2S bus specification, 1996), bus master: 16-bit stereo.
; outPin[0] = SCK (bit clock), outPin[1] = WS (word select, 0 = left), outPin[2] = SD (data).
;
; Bit cell: 35 cycles = 700 ns, SCK = 1.4286 MHz. SCK falls at cycle 0 and rises at cycle 18:
; low 18 cycles (360 ns), high 17 cycles (340 ns), both >= 0.35 T (245 ns). SD changes 1 cycle
; and WS 6 or 7 cycles after SCK falls (spec: transmitter delay <= 0.8 T = 560 ns), so both are
; stable for >= 11 cycles (220 ns) before the receiver samples on the rising edge (>= 0.2 T).
; Frame: 32 cells (16 left + 16 right), MSB first, WS changes with the LSB of the previous word
; (one bit before the MSB, as I2S requires). Sample rate 50 MHz / (35 x 32) = 44,642.86 Hz:
; +1.23 % from 44.1 kHz (the nearest integer cell; 32 or 33 cycles would give 48,828 Hz
; (+1.73 %) or 47,348 Hz (-1.36 %) against 48 kHz).
;
; Host protocol: bytes in the order L high, L low, R high, R low, one frame per 4 bytes. The first
; byte starts the clock after two lead-in cells, WS = 1 then WS = 0 (the last two bits of a
; silent right word, so a receiver sees WS change on a clock edge before the first left word);
; from then on the clock never stops: if the FIFO is empty when a byte is due, that byte is sent
; as 0 (silence). The host keeps the FIFO fed in streaming mode (a byte lasts 280 cycles, a
; streamed push takes 64).
;
; Registers: r0 = byte being sent, r1 = bits left in the byte, r2 = bytes left in the frame,
; r3 = scratch.

        SETPIN  0x3, 0x7            ;  0 SCK = 1, WS = 1, SD = 0 (before enabling: no glitch)
        SETOE   0x7, 0x7            ;  1
i2s_idle:
        HOST_RX r0                  ;  2 first byte (L high) starts the clock
        JC      i2s_lead            ;  3
        JMP     i2s_idle            ;  4
i2s_lead:
        SETPIN  0x0, 0x1            ;  5 t0: SCK falls, WS = 1 (lead-in cell 1)
        NOP     16                  ;  6 t1..17
        SETPIN  0x1, 0x1            ;  7 t18: SCK rises
        NOP     15                  ;  8 t19..34
        SETPIN  0x0, 0x3            ;  9 t0: SCK falls, WS = 0 (lead-in cell 2)
        LDI     r2, 4               ; 10 t1
        LDI     r1, 7               ; 11 t2
        NOP     14                  ; 12 t3..17
        SETPIN  0x1, 0x1            ; 13 t18: SCK rises
        NOP     15                  ; 14 t19..34
i2s_bit:                            ;    bits 7..1 of a byte
        SETPIN  0x0, 0x1            ; 15 t0: SCK falls
        OUTBIT  r0, 2, 0, 0, 1      ; 16 t1: SD = next bit, MSB first
        NOP     15                  ; 17 t2..17
        SETPIN  0x1, 0x1            ; 18 t18: SCK rises (receiver samples)
        NOP     14                  ; 19 t19..33
        DJNZ    r1, i2s_bit         ; 20 t34
i2s_last:                           ;    bit 0 of a byte (an LSB of a word when r2 becomes 2 or 0)
        SETPIN  0x0, 0x1            ; 21 t0
        OUTBIT  r0, 2, 0, 0, 1      ; 22 t1
        DEC     r2                  ; 23 t2: bytes left after this one: 3, 2, 1, 0
        LDI     r3, 2               ; 24 t3
        CMPEQ   r2, r3              ; 25 t4
        JC      i2s_ws1             ; 26 t5: LSB of the left word: WS = 1
        JNZ     r2, i2s_keep        ; 27 t6: high byte of a word: WS unchanged
        SETPIN  0x0, 0x2            ; 28 t7: LSB of the right word: WS = 0
        LDI     r2, 4               ; 29 t8: next frame
        JMP     i2s_done            ; 30 t9
i2s_ws1:
        SETPIN  0x2, 0x2            ; 31 t6
        NOP     1                   ; 32 t7..8
        JMP     i2s_done            ; 33 t9
i2s_keep:
        NOP     2                   ; 34 t7..9
i2s_done:
        NOP     7                   ; 35 t10..17
        SETPIN  0x1, 0x1            ; 36 t18: SCK rises
        HOST_RX r0                  ; 37 t19: next byte
        JC      i2s_got             ; 38 t20
        LDI     r0, 0               ; 39 t21: FIFO empty: silence
        JMP     i2s_next            ; 40 t22
i2s_got:
        NOP     1                   ; 41 t21..22
i2s_next:
        LDI     r1, 7               ; 42 t23
        NOP     9                   ; 43 t24..33
        JMP     i2s_bit             ; 44 t34 -> next cell at t35
