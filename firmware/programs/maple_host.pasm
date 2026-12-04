; Plumb SEGA Maple bus (Dreamcast) frame sender, host side, about 2 Mbit/s at 50 MHz.
; Lane 2 on the bidirectional pads: pin 0 = SDCKA, pin 1 = SDCKB. Driven only while a frame
; goes out, released (pulled up) otherwise.
;
; Line coding: the two lines take turns as clock and data. A bit is sampled when one line
; falls, from the other line: on an SDCKA fall the bit is SDCKB, on an SDCKB fall it is SDCKA.
; Bits go MSB first, two per 50-cycle (1 us) pair:
;   t0 SDCKA high, t1 SDCKB = bit 1, t13 SDCKA falls (bit 1),
;   t25 SDCKB high, t26 SDCKA = bit 2, t38 SDCKB falls (bit 2)
; = 2 Mbit/s inside a byte; between bytes the next pair starts a few cycles later.
; Start pattern: SDCKA low, then 4 SDCKB low pulses, SDCKA high. End pattern: SDCKB low,
; SDCKA low-high twice, then SDCKB high. Each pattern edge is 12..13 cycles (250 ns) apart.
;
; Host protocol (HOST_RX): a frame's bytes in wire order, starting with the data size byte n
; (number of 32-bit data words after the 4-byte header): 4 x (n + 1) bytes. The program adds
; the checksum byte (XOR of all frame bytes) and the end pattern.
;
; Registers: r0 = byte, r1 = pair / pulse count, r2 = checksum, r3 = bytes left.

        SETPIN  0x3, 0x3            ;  0 both high when driven
        SETOE   0x0, 0x3            ;  1 released while idle
mp_idle:
        HOST_RX r0                  ;  2 size byte
        JC      mp_frame            ;  3
        JMP     mp_idle             ;  4
mp_frame:
        SETOE   0x3, 0x3            ;  5 drive both (high)
        MOV     r3, r0              ;  6 bytes = 4 (n + 1) + checksum
        ADDI    r3, 1               ;  7
        SHL     r3                  ;  8
        SHL     r3                  ;  9
        ADDI    r3, 1               ; 10
        LDI     r2, 0               ; 11 checksum
        NOP     11                  ; 12
        SETPIN  0x0, 0x1            ; 13 start: SDCKA low
        LDI     r1, 4               ; 14
mp_spulse:
        NOP     10                  ; 15
        SETPIN  0x0, 0x2            ; 16 SDCKB low
        NOP     11                  ; 17
        SETPIN  0x2, 0x2            ; 18 SDCKB high
        DJNZ    r1, mp_spulse       ; 19 4 pulses
        NOP     11                  ; 20
        SETPIN  0x1, 0x1            ; 21 SDCKA high: end of the start pattern
mp_byte:
        XOR     r2, r0              ; 22
        LDI     r1, 4               ; 23 4 pairs
mp_pair:
        SETPIN  0x1, 0x1            ; 24 t0: SDCKA high
        OUTBIT  r0, 1, 11, 0, 1     ; 25 t1..t12: SDCKB = next bit
        SETPIN  0x0, 0x1            ; 26 t13: SDCKA falls: bit on SDCKB
        NOP     10                  ; 27 t14..t24
        SETPIN  0x2, 0x2            ; 28 t25: SDCKB high
        OUTBIT  r0, 0, 11, 0, 1     ; 29 t26..t37: SDCKA = next bit
        SETPIN  0x0, 0x2            ; 30 t38: SDCKB falls: bit on SDCKA
        NOP     9                   ; 31 t39..t48
        DJNZ    r1, mp_pair         ; 32 t49
        DEC     r3                  ; 33
        JZ      r3, mp_end          ; 34 checksum sent
        LDI     r1, 1               ; 35
        CMPEQ   r3, r1              ; 36
        JC      mp_cks              ; 37 next is the checksum
mp_get:
        HOST_RX r0                  ; 38 next frame byte
        JC      mp_byte             ; 39
        JMP     mp_get              ; 40
mp_cks:
        MOV     r0, r2              ; 41
        JMP     mp_byte             ; 42
mp_end:
        SETPIN  0x1, 0x1            ; 43 end: SDCKA high (SDCKB is low)
        NOP     11                  ; 44
        SETPIN  0x0, 0x1            ; 45 SDCKA low
        NOP     11                  ; 46
        SETPIN  0x1, 0x1            ; 47 SDCKA high
        NOP     11                  ; 48
        SETPIN  0x0, 0x1            ; 49 SDCKA low
        NOP     11                  ; 50
        SETPIN  0x1, 0x1            ; 51 SDCKA high
        NOP     11                  ; 52
        SETPIN  0x2, 0x2            ; 53 SDCKB high
        NOP     11                  ; 54
        SETOE   0x0, 0x3            ; 55 release
        JMP     mp_idle             ; 56
