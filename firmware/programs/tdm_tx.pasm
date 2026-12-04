; Plumb TDM audio transmitter (DSP/TDM format with a one-bit frame-sync pulse), bus master:
; 4 slots of 16 bits per frame (TDM4), MSB first.
; outPin[0] = BCLK (bit clock), outPin[1] = FSYNC (frame sync), outPin[2] = SDATA.
;
; Bit cell: 16 cycles = 320 ns, BCLK = 3.125 MHz. BCLK falls at cycle 0 and rises at cycle 8
; (50 % duty); SDATA changes 1 cycle and FSYNC 3 cycles after BCLK falls, 5..7 cycles (100..140 ns)
; before the receiver samples on the rising edge. A frame is 64 cells; FSYNC is high for one
; cell, the cell before the first bit of slot 0 (the "1-bit delay" of DSP mode A / TDM, as used
; by TI McASP, TDM codecs such as TLV320AIC3104 and sigrok's tdm_audio decoder).
; Frame rate 50 MHz / (16 x 64) = 48,828.1 Hz: +1.73 % from 48 kHz (TDM4 at 48 kHz needs a
; 3.072 MHz BCLK, 16.28 cycles per bit; 16 is the nearest integer cell). Frames are back to back.
;
; Host protocol: 8 bytes per frame, slot 0 high, slot 0 low, ..., slot 3 low. The first byte
; starts the clock (after one lead-in cell with FSYNC = 1); from then on the clock never stops:
; a byte due while the FIFO is empty is sent as 0 (silence). Stream the frames (a byte lasts
; 128 cycles, a streamed push takes 64).
;
; Registers: r0 = byte being sent, r1 = bits left in the byte, r2 = bytes left in the frame.

        SETPIN  0x1, 0x7            ;  0 BCLK = 1, FSYNC = 0, SDATA = 0 (before enabling)
        SETOE   0x7, 0x7            ;  1
tdm_idle:
        HOST_RX r0                  ;  2 first byte (slot 0 high) starts the clock
        JC      tdm_lead            ;  3
        JMP     tdm_idle            ;  4
tdm_lead:
        SETPIN  0x2, 0x3            ;  5 t0: BCLK falls, FSYNC = 1 (lead-in cell)
        LDI     r2, 8               ;  6 t1
        LDI     r1, 7               ;  7 t2
        NOP     4                   ;  8 t3..7
        SETPIN  0x1, 0x1            ;  9 t8: BCLK rises
        NOP     6                   ; 10 t9..15
tdm_bit:                            ;    bits 7..1 of a byte
        SETPIN  0x0, 0x3            ; 11 t0: BCLK falls, FSYNC = 0
        OUTBIT  r0, 2, 0, 0, 1      ; 12 t1: SDATA = next bit, MSB first
        NOP     5                   ; 13 t2..7
        SETPIN  0x1, 0x1            ; 14 t8: BCLK rises (receiver samples)
        NOP     5                   ; 15 t9..14
        DJNZ    r1, tdm_bit         ; 16 t15
tdm_last:                           ;    bit 0 of a byte
        SETPIN  0x0, 0x3            ; 17 t0
        OUTBIT  r0, 2, 0, 0, 1      ; 18 t1
        DJNZ    r2, tdm_nofs        ; 19 t2: more bytes in this frame?
        SETPIN  0x2, 0x2            ; 20 t3: last bit of the frame: FSYNC = 1
        LDI     r2, 8               ; 21 t4
        JMP     tdm_fetch           ; 22 t5
tdm_nofs:
        NOP     2                   ; 23 t3..5
tdm_fetch:
        HOST_RX r0                  ; 24 t6: next byte
        NOP     0                   ; 25 t7
        SETPIN  0x1, 0x1            ; 26 t8: BCLK rises
        JC      tdm_got             ; 27 t9
        LDI     r0, 0               ; 28 t10: FIFO empty: silence
        JMP     tdm_next            ; 29 t11
tdm_got:
        NOP     1                   ; 30 t10..11
tdm_next:
        LDI     r1, 7               ; 31 t12
        NOP     1                   ; 32 t13..14
        JMP     tdm_bit             ; 33 t15 -> next cell at t16
