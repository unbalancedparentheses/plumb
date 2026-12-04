; Plumb Philips RC-5 infrared remote transmitter at the 50 MHz design clock.
; outPin[0] = envelope, active low (an IR receiver module's output: low while the 36 kHz
;             carrier is on); outPin[1] = the same envelope active high, to gate a modulator.
; No carrier is generated (see docs/CENSUS.md).
;
; RC-5: 14 bits, MSB first, bi-phase: a 1 is a space then a mark, a 0 a mark then a space.
; Half bit: 44,444 cycles = 888.88 us (RC-5: 32 carrier periods at 36 kHz = 888.89 us);
; bit 88,888 cycles = 1.77776 ms (1.7778 ms).
; Host protocol: two bytes. Byte 0 = the first 8 bits (S1, S2, toggle, address A4..A0), byte 1
; = the last 6 (command C5..C0) in its top 6 bits. Any bit pattern is sent as given, so the
; extended RC-5 form (S2 = inverted command bit 6) works too. Queue both bytes before the frame.
; Registers: r0 = byte being sent, r1 = bits left in it, r2 = delay count, r3 = 1 if byte 1
; is still to come.

        SETPIN  0x1, 0x3            ;  0 idle: envelope off
        SETOE   0x3, 0x3            ;  1
rc_idle:
        HOST_RX r0                  ;  2 byte 0 starts a frame
        JC      rc_start            ;  3
        JMP     rc_idle             ;  4
rc_start:
        LDI     r1, 8               ;  5
        LDI     r3, 1               ;  6
        SHL     r0                  ;  7 carry <- first bit
        JMP     rc_bit              ;  8

; Bit cell: first half at t=0, second half at 44,444, next cell at 88,888. Carry = the bit.
rc_bit:
        JC      rc_one              ;  9 t=-1
        SETPIN  0x2, 0x3            ; 10 t=0: 0, first half mark
        JMP     rc_h1               ; 11 t=1
rc_one:
        SETPIN  0x1, 0x3            ; 12 t=0: 1, first half space
        NOP     0                   ; 13 t=1
rc_h1:
        LDI     r2, 177             ; 14 t=2
rc_l1:
        NOP     249                 ; 15 177 x 251 = 44,427: t=3..44,429
        DJNZ    r2, rc_l1           ; 16
        NOP     12                  ; 17 t=44,430..44,442
        JC      rc_one2             ; 18 t=44,443
        SETPIN  0x1, 0x3            ; 19 t=44,444: 0, second half space
        JMP     rc_h2               ; 20 t=44,445
rc_one2:
        SETPIN  0x2, 0x3            ; 21 t=44,444: 1, second half mark
        NOP     0                   ; 22 t=44,445
rc_h2:
        LDI     r2, 177             ; 23 t=44,446
rc_l2:
        NOP     249                 ; 24 t=44,447..88,873
        DJNZ    r2, rc_l2           ; 25
        DEC     r1                  ; 26 t=88,874
        JZ      r1, rc_next         ; 27 t=88,875
        SHL     r0                  ; 28 t=88,876: carry <- next bit
        NOP     8                   ; 29 t=88,877..88,885
        JMP     rc_bit              ; 30 t=88,886 -> JC at 88,887, next cell at 88,888
rc_next:
        JZ      r3, rc_end          ; 31 t=88,876
        HOST_RX r0                  ; 32 t=88,877: byte 1
        LDI     r1, 6               ; 33 t=88,878
        LDI     r3, 0               ; 34 t=88,879
        SHL     r0                  ; 35 t=88,880
        NOP     4                   ; 36 t=88,881..88,885
        JMP     rc_bit              ; 37 t=88,886
rc_end:
        NOP     10                  ; 38 t=88,877..88,887
        SETPIN  0x1, 0x3            ; 39 t=88,888: idle (ends a final mark half)
        JMP     rc_idle             ; 40
