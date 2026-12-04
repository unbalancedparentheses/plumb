; Plumb Philips RC-6 mode 0 infrared remote transmitter at the 50 MHz design clock.
; outPin[0] = envelope, active low (an IR receiver module's output: low while the 36 kHz
;             carrier is on). No carrier is generated (see docs/CENSUS.md).
;
; RC-6, unit t = 22,222 cycles = 444.44 us (16 periods of 36 kHz = 444.44 us):
;   leader       mark 6 t (2.667 ms), space 2 t
;   start bit    1: mark t, space t
;   mode bits    3 bits, mode 0 = 000 (a 0 is space t, mark t)
;   trailer      the toggle bit, double width: 1 = mark 2 t, space 2 t; 0 = space 2 t, mark 2 t
;   data         8-bit address, 8-bit command, MSB first (1 = mark t then space t)
;   then         space for at least 6 t (signal-free time) before the next frame can start
; Host protocol: toggle (0 or 1; it starts the frame), address, command. Queue all three.
; Registers: r0, r3 = header slot shift register / the data byte (r0 inverted), r1 = count,
; r2 = delay count.

        SETPIN  0x1, 0x1            ;  0 idle: envelope off
        SETOE   0x1, 0x1            ;  1
rc6_idle:
        HOST_RX r1                  ;  2 toggle bit starts a frame
        JC      rc6_start           ;  3
        JMP     rc6_idle            ;  4
rc6_start:
        LDI     r3, 0xB0            ;  5 header slots 9..16, toggle 0: 10 1100 00
        JZ      r1, rc6_t0          ;  6
        LDI     r3, 0x8C            ;  7 toggle 1: 10 0011 00
rc6_t0:
        LDI     r0, 0xDA            ;  8 header slots 1..8: leader space 11, start 01, mode 101010
        SETPIN  0x0, 0x1            ;  9 t=0: leader mark
        LDI     r1, 3               ; 10 t=1
rc6_lo:
        LDI     r2, 177             ; 11 3 x (1 + 177 x 251 + 1) = 133,287
rc6_li:
        NOP     249                 ; 12
        DJNZ    r2, rc6_li          ; 13
        DJNZ    r1, rc6_lo          ; 14 last at t=133,288
        NOP     37                  ; 15 t=133,289..133,326
        LDI     r1, 14              ; 16 t=133,327: 14 header slots of t each
rc6_pad:
        NOP     3                   ; 17 t=-4..-1 (the leader end, and between header slots)
; Header slot: pin0 <- MSB of r0 at t=0; the 16-bit r0:r3 shifts left by one.
rc6_hs:
        OUTBIT  r0, 0, 0, 0, 1      ; 18 t=0 (leader mark end at 133,332 = 6 t)
        SHL     r3                  ; 19 t=1
        LDI     r2, 0               ; 20 t=2
        SHLC    r2                  ; 21 t=3: r2 = r3's old MSB
        OR      r0, r2              ; 22 t=4
        LDI     r2, 88              ; 23 t=5
rc6_hl:
        NOP     249                 ; 24 88 x 251 = 22,088: t=6..22,093
        DJNZ    r2, rc6_hl          ; 25
        NOP     122                 ; 26 t=22,094..22,216
        DJNZ    r1, rc6_pad         ; 27 t=22,217 -> next slot at 22,222
        HOST_RX r3                  ; 28 t=22,218: address
        LDI     r1, 16              ; 29 t=22,219: 16 data bits
        MOV     r0, r3              ; 30 t=22,220
        NOT     r0                  ; 31 t=22,221
; Data cell: first half pin0 = ~bit (r0 = ~data), second half pin0 = bit (r3 = data).
rc6_cell:
        OUTBIT  r0, 0, 0, 0, 1      ; 32 t=0
        LDI     r2, 88              ; 33 t=1
rc6_c1:
        NOP     249                 ; 34 t=2..22,089
        DJNZ    r2, rc6_c1          ; 35
        NOP     131                 ; 36 t=22,090..22,221
        OUTBIT  r3, 0, 0, 0, 1      ; 37 t=22,222
        LDI     r2, 88              ; 38 t=22,223
rc6_c2:
        NOP     249                 ; 39 t=22,224..44,311
        DJNZ    r2, rc6_c2          ; 40
        DEC     r1                  ; 41 t=44,312
        JZ      r1, rc6_end         ; 42 t=44,313
        LDI     r2, 8               ; 43 t=44,314
        CMPEQ   r1, r2              ; 44 t=44,315: 8 bits left: the command byte is next
        JC      rc6_ref             ; 45 t=44,316
        NOP     125                 ; 46 t=44,317..44,442
        JMP     rc6_cell            ; 47 t=44,443 -> next cell at 44,444
rc6_ref:
        HOST_RX r3                  ; 48 t=44,317: command
        MOV     r0, r3              ; 49 t=44,318
        NOT     r0                  ; 50 t=44,319
        NOP     122                 ; 51 t=44,320..44,442
        JMP     rc6_cell            ; 52 t=44,443
rc6_end:
        NOP     129                 ; 53 t=44,314..44,443
        SETPIN  0x1, 0x1            ; 54 t=44,444: space (ends a final mark half)
        LDI     r1, 3               ; 55 signal-free time: 3 x (1 + 178 x 251 + 1) cycles
rc6_go:
        LDI     r2, 178             ; 56 = 134,040 cycles = 2.68 ms >= 6 t (2.667 ms)
rc6_gi:
        NOP     249                 ; 57
        DJNZ    r2, rc6_gi          ; 58
        DJNZ    r1, rc6_go          ; 59
        JMP     rc6_idle            ; 60
