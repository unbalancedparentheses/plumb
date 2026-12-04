; Plumb ISO/IEC 14443 type A reader-to-card (PCD to PICC) modified Miller encoder at 106 kbit/s,
; 50 MHz design clock.
; outPin[0] = carrier enable: 1 = 13.56 MHz field on, 0 = pause (100 % ASK); it keys the
;             reader's carrier driver. No 13.56 MHz carrier is generated (see docs/CENSUS.md).
;
; ISO 14443-2 type A, 106 kbit/s: bit time 128/fc = 9.4395 us; here 472 cycles = 9.44 us
; (+0.004 %). Pause t1 = 125 cycles = 2.5 us (spec 28/fc..40.5/fc = 2.06..2.99 us).
; Sequences: X = pause in the second half (starts 236 cycles = half a bit into the bit),
; Y = no pause, Z = pause at the start of the bit. Logic 1 = X; logic 0 = Y, but Z if the
; previous bit was 0 or it is the first bit; start of frame = Z; end of frame = logic 0, then Y.
; Every pause starts 2 cycles into its bit cell (Z) or 238 cycles (X).
; Host protocol: N = number of frame bits (7 for a short frame such as REQA 0x26; 9 per byte for
; standard frames, the host adds the odd parity bits), then ceil(N/8) bytes, bits LSB first.
; Queue N and the first byte; stream the rest (one byte per 8 bits, 75 us).
; Registers: r0 = bits of the current byte with a 1 above them (0 = take the next byte),
; r1 = cells left (SOF + N + EOF), r2 = scratch, r3 = previous bit.

        SETPIN  0x1, 0x1            ;  0 field on (set before enabling: no pause)
        SETOE   0x1, 0x1            ;  1
mil_idle:
        HOST_RX r1                  ;  2 N
        JC      mil_start           ;  3
        JMP     mil_idle            ;  4
mil_start:
        ADDI    r1, 2               ;  5 cells: SOF + N bits + EOF
        LDI     r0, 0               ;  6 empty: the first data bit takes the first byte
        LDI     r3, 0               ;  7 SOF is a Z
        SETC    0                   ;  8 SOF = logic 0
        JMP     mil_cell            ;  9

; Cell: t=0 here, carry = the bit, next cell at 472.
mil_cell:
        JC      mil_x               ; 10 t=0
        JNZ     r3, mil_y           ; 11 t=1: 0 after a 1: Y
        SETPIN  0x0, 0x1            ; 12 t=2: Z: pause
        NOP     123                 ; 13 t=3..126
        SETPIN  0x1, 0x1            ; 14 t=127: pause 125 cycles
        LDI     r3, 0               ; 15 t=128
        NOP     255                 ; 16 t=129..384
        NOP     13                  ; 17 t=385..398
        JMP     mil_tail            ; 18 t=399
mil_y:
        LDI     r3, 0               ; 19 t=2
        NOP     255                 ; 20 t=3..258
        NOP     139                 ; 21 t=259..398
        JMP     mil_tail            ; 22 t=399
mil_x:
        LDI     r3, 1               ; 23 t=1
        NOP     235                 ; 24 t=2..237
        SETPIN  0x0, 0x1            ; 25 t=238: X: pause half a bit after Z's
        NOP     123                 ; 26 t=239..362
        SETPIN  0x1, 0x1            ; 27 t=363
        NOP     34                  ; 28 t=364..398
        JMP     mil_tail            ; 29 t=399
mil_tail:
        DEC     r1                  ; 30 t=400
        JZ      r1, mil_idle        ; 31 t=401: EOF sent; the field stays on (Y)
        LDI     r2, 1               ; 32 t=402
        CMPEQ   r1, r2              ; 33 t=403: one cell left: the EOF logic 0
        JC      mil_eof             ; 34 t=404
        SHR     r0                  ; 35 t=405: carry <- next bit
        JNZ     r0, mil_have        ; 36 t=406
        HOST_RX r0                  ; 37 t=407: that was the marker: next byte
        SETC    1                   ; 38 t=408
        SHRC    r0                  ; 39 t=409: carry <- bit 0, marker 1 in bit 7
        JMP     mil_join            ; 40 t=410
mil_have:
        NOP     3                   ; 41 t=407..410
mil_join:
        NOP     59                  ; 42 t=411..470
        JMP     mil_cell            ; 43 t=471 -> next cell at 472
mil_eof:
        SETC    0                   ; 44 t=405
        NOP     64                  ; 45 t=406..470
        JMP     mil_cell            ; 46 t=471
