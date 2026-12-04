; Plumb EM4205/EM4305 RFID reader downlink: 125 kHz field with write gaps.
; outPin[0] = coil driver input (the 125 kHz field: carrier on = toggling, field off = held low).
;
; Field clock (FC): 400 cycles = 8 us = 125.000 kHz; the carrier is high 200 cycles, low 200.
; Reader-to-tag coding (EM4305 "write" modulation as sigrok's em4305 decoder measures it):
; a command starts with a first field stop of 60 FC; then each bit lasts 32 FC: a 1 keeps the
; field on for 32 FC, a 0 keeps it on for 16 FC and stops it for 16 FC. Every carrier edge stays
; on the 200-cycle grid, also across bits and bytes (the bookkeeping is done in the last
; half-period of a bit, padded to a fixed length).
;
; Host protocol: a count m (1..31) then m bytes, bits sent MSB first. Pad the last byte with 1s:
; a 1 is unmodulated field, the same as the idle field that follows. The field runs whenever
; the lane is enabled. The first data byte must be in the FIFO 24,000 cycles after the count is
; taken (the first field stop lasts that long); stream the rest (a byte lasts 102,400 cycles).
;
; Registers: r0 = byte being sent, r1 = bits left, r2 = FC count, r3 = scratch.

        SETPIN  0x0, 0x1            ;  0
        SETOE   0x1, 0x1            ;  1
em_idle:
        SETPIN  0x1, 0x1            ;  2 t0: one FC of unmodulated field
        NOP     198                 ;  3 t1..t199
        SETPIN  0x0, 0x1            ;  4 t200
        HOST_RX r1                  ;  5 t201: count?
        JC      em_frame            ;  6 t202
        NOP     195                 ;  7 t203..t398
        JMP     em_idle             ;  8 t399
em_frame:
        SHL     r1                  ;  9 t203
        SHL     r1                  ; 10 t204
        SHL     r1                  ; 11 t205: r1 = 8 m bits
        LDI     r2, 95              ; 12 t206: first field stop: no edge until t24400 (60 FC)
em_ffs:
        NOP     250                 ; 13 95 x 252 cycles
        DJNZ    r2, em_ffs          ; 14 t207..t24146
        NOP     246                 ; 15 t24147..t24393
        HOST_RX r0                  ; 16 t24394: first byte
        JC      em_nb               ; 17 t24395
        JMP     em_idle             ; 18 none: abandon the command
em_zero:                            ;    the field stays off: the next bit starts 16 FC after
        LDI     r2, 26              ; 19 f203
em_zl:
        NOP     250                 ; 20 26 x 252 cycles
        DJNZ    r2, em_zl           ; 21 f204..f6755
        NOP     31                  ; 22 f6756..f6787
em_bk:                              ;    b0 = 12 cycles before the next carrier rise
        DEC     r1                  ; 23 b0
        JZ      r1, em_end          ; 24 b1
        MOV     r3, r1              ; 25 b2
        LDI     r2, 7               ; 26 b3
        AND     r3, r2              ; 27 b4
        JNZ     r3, em_same         ; 28 b5
        HOST_RX r0                  ; 29 b6: next byte (streamed by the host in time)
        JMP     em_nb               ; 30 b7
em_same:
        NOP     1                   ; 31 b6..b7
em_nb:
        SHL     r0                  ; 32 b8: carry = next bit, MSB first
        JC      em_n1               ; 33 b9
        LDI     r2, 15              ; 34 b10: a 0: 15 + 1 FC of field
        JMP     em_on               ; 35 b11
em_n1:
        NOP     0                   ; 36 b10
        LDI     r2, 31              ; 37 b11: a 1: 31 + 1 FC of field
em_on:
        SETPIN  0x1, 0x1            ; 38 t0 = b12
        NOP     198                 ; 39 t1..t199
        SETPIN  0x0, 0x1            ; 40 t200
        NOP     197                 ; 41 t201..t398
        DJNZ    r2, em_on           ; 42 t399
        SETPIN  0x1, 0x1            ; 43 f0: the last FC of field of this bit
        NOP     198                 ; 44 f1..f199
        SETPIN  0x0, 0x1            ; 45 f200
        JC      em_one              ; 46 f201 (carry is still the bit)
        JMP     em_zero             ; 47 f202 -> em_zero at f203
em_one:
        NOP     184                 ; 48 f202..f386
        JMP     em_bk               ; 49 f387 -> b0 = f388, the next rise at f400
em_end:
        NOP     8                   ; 50 b2..b10
        JMP     em_idle             ; 51 b11 -> carrier rise at b12, on the grid
