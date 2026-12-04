; Plumb XY2-100 galvanometer controller (transmitter), X and Y axes, 16-bit position frames.
; outPin[0] = CLOCK, outPin[1] = SYNC, outPin[2] = X data, outPin[3] = Y data, single ended (an
; RS-422 driver such as the AM26LS31 makes the differential pairs the standard uses).
;
; Clock: 25 cycles = 500 ns, 2.000 MHz exactly (the XY2-100 clock). CLOCK rises at cycle 0 and
; falls at cycle 12 (high 240 ns, low 260 ns). The transmitter changes SYNC and data after the
; rising edge (SYNC at cycle 0, X at 1, Y at 4) and the galvo samples them on the falling edge.
; Frame: 20 clocks = 10 us (100 kHz): control bits 0 0 1 (16-bit position frame), 16 position
; bits MSB first, then the parity bit, even parity over all 20 bits. SYNC is 1 for the first 19
; bits and 0 for the parity bit. Frames go back to back while the host keeps up.
; The parity bits are computed here, per axis, from the bits as they are sent.
;
; Host protocol: 4 bytes per frame, each byte four bit-times of the 16 position bits as (X, Y)
; pairs, MSB first: byte bit 7 = X bit 15, bit 6 = Y bit 15, bit 5 = X bit 14, ...
; The first byte of a frame starts it; if the FIFO is empty when the next frame would start, the
; clock stops (low) until the host sends more. A byte due inside a frame while the FIFO is empty
; is sent as 0 bits (the frame stays well formed). Stream frames (a byte lasts 125 cycles, a
; streamed push takes 64).
;
; Registers: r0 = byte being sent, r1 = bit-times left in the byte, r2 = bytes left in the frame,
; r3 = parity: bit 0 counts the X ones, bit 7 toggles with each Y one.

        SETPIN  0x0, 0xF            ;  0 all low (before enabling)
        SETOE   0xF, 0xF            ;  1
xy_idle:
        HOST_RX r0                  ;  2 first byte of a frame
        JC      xy_frame            ;  3
        JMP     xy_idle             ;  4
xy_frame:                           ;    control bit 1 = 0
        SETPIN  0x3, 0xF            ;  5 t0: CLOCK rises, SYNC = 1, X = Y = 0
        LDI     r3, 0x81            ;  6 t1: control bit 3 (a 1) counted in both parities
        LDI     r2, 4               ;  7 t2
        LDI     r1, 4               ;  8 t3
        NOP     7                   ;  9 t4..11
        SETPIN  0x0, 0x1            ; 10 t12: CLOCK falls (galvo samples)
        NOP     11                  ; 11 t13..24
                                    ;    control bit 2 = 0
        SETPIN  0x1, 0x1            ; 12 t0
        NOP     10                  ; 13 t1..11
        SETPIN  0x0, 0x1            ; 14 t12
        NOP     11                  ; 15 t13..24
                                    ;    control bit 3 = 1
        SETPIN  0xD, 0xD            ; 16 t0: CLOCK rises, X = Y = 1
        NOP     10                  ; 17 t1..11
        SETPIN  0x0, 0x1            ; 18 t12
        NOP     11                  ; 19 t13..24
xy_bit:                             ;    16 position bits
        SETPIN  0x1, 0x1            ; 20 t0: CLOCK rises
        OUTBIT  r0, 2, 0, 0, 1      ; 21 t1: X = next bit
        JC      xy_x1               ; 22 t2
        JMP     xy_y                ; 23 t3
xy_x1:
        ADDI    r3, 1               ; 24 t3: X parity
xy_y:
        OUTBIT  r0, 3, 0, 0, 1      ; 25 t4: Y = next bit
        JC      xy_y1               ; 26 t5
        JMP     xy_lo               ; 27 t6
xy_y1:
        ADDI    r3, 0x80            ; 28 t6: Y parity
xy_lo:
        NOP     4                   ; 29 t7..11
        SETPIN  0x0, 0x1            ; 30 t12: CLOCK falls
        DJNZ    r1, xy_more         ; 31 t13
        DJNZ    r2, xy_fetch        ; 32 t14
        NOP     9                   ; 33 t15..24: all 16 bits sent, parity next
                                    ;    parity bit
        SETPIN  0x1, 0x3            ; 34 t0: CLOCK rises, SYNC = 0
        OUTBIT  r3, 3, 0, 0, 1      ; 35 t1: Y = Y parity (bit 7); r3 <<= 1
        SHR     r3                  ; 36 t2
        OUTBIT  r3, 2, 0, 0, 0      ; 37 t3: X = X parity (bit 0)
        NOP     7                   ; 38 t4..11
        SETPIN  0x0, 0x1            ; 39 t12
        HOST_RX r0                  ; 40 t13: first byte of the next frame
        JC      xy_cont             ; 41 t14
        JMP     xy_idle             ; 42 t15: none: the clock stops
xy_cont:
        NOP     8                   ; 43 t15..23
        JMP     xy_frame            ; 44 t24
xy_more:
        NOP     9                   ; 45 t14..23
        JMP     xy_bit              ; 46 t24
xy_fetch:
        HOST_RX r0                  ; 47 t15: next byte
        JC      xy_ok               ; 48 t16
        LDI     r0, 0               ; 49 t17: late: zeros
        JMP     xy_k                ; 50 t18
xy_ok:
        NOP     1                   ; 51 t17..18
xy_k:
        LDI     r1, 4               ; 52 t19
        NOP     3                   ; 53 t20..23
        JMP     xy_bit              ; 54 t24
