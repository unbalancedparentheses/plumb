; Plumb ATA5577/T55xx RFID reader-to-tag downlink (125 kHz, fixed-bit-length encoding).
; outPin[0] = carrier enable of the reader's coil driver: a 125 kHz square wave while the field
; is on, held low while it is off (a gap).
;
; Timing, Tc = one carrier period = 8 us = 400 cycles (200 high, 200 low; exactly 125 kHz):
;   idle         field on (the tag is powered and listening)
;   start gap    40 Tc field off (ATA5577: 10..50 Tc)
;   bit 0        24 Tc field on (tag window 16..32 Tc)
;   bit 1        56 Tc field on (tag window 48..64 Tc)
;   write gap    24 Tc field off after every bit (ATA5577: 8..30 Tc)
; then the field stays on. A few cycles of bookkeeping lengthen the field-on time of a bit
; (up to 9 cycles, 0.02 Tc).
;
; Host protocol: N = number of bits (for example 38 for a standard write: opcode 10, lock bit,
; 32 data bits, 3 address bits), then ceil(N/8) bytes holding the bits MSB first. N and the
; first byte must be queued together; the rest are taken one per 8 bits.
;
; Registers: r0 = byte with a sentinel 1 below its remaining bits, r1 = bits left, r2 = Tc count.

        SETPIN  0x0, 0x1            ;  0 coil off
        SETOE   0x1, 0x1            ;  1
t5_idle:                            ;    field on: one carrier period per pass
        SETPIN  0x1, 0x1            ;  2 t=0
        NOP     198                 ;  3 t=1..199
        SETPIN  0x0, 0x1            ;  4 t=200
        NOP     195                 ;  5 t=201..396
        HOST_RX r1                  ;  6 t=397: N?
        JC      t5_go               ;  7 t=398
        JMP     t5_idle             ;  8 t=399 -> next period at 400
t5_go:
        HOST_RX r0                  ;  9 first byte
        SETC    1                   ; 10
        SHLC    r0                  ; 11 carry <- first bit, sentinel 1 into bit 0
        LDI     r2, 40              ; 12 start gap: 40 Tc field off
t5_sg:
        NOP     255                 ; 13
        NOP     142                 ; 14
        DJNZ    r2, t5_sg           ; 15 400 cycles per Tc
t5_bit:                             ;    carry = bit
        LDI     r2, 24              ; 16 a 0: 24 Tc of field
        JC      t5_b1               ; 17
        JMP     t5_on               ; 18
t5_b1:
        LDI     r2, 56              ; 19 a 1: 56 Tc of field
t5_on:
        SETPIN  0x1, 0x1            ; 20 t=0
        NOP     198                 ; 21 t=1..199
        SETPIN  0x0, 0x1            ; 22 t=200
        NOP     197                 ; 23 t=201..398
        DJNZ    r2, t5_on           ; 24 t=399 -> 400 cycles per Tc
        LDI     r2, 24              ; 25 write gap: 24 Tc field off
t5_wg:
        NOP     255                 ; 26
        NOP     142                 ; 27
        DJNZ    r2, t5_wg           ; 28
        DEC     r1                  ; 29 one bit sent
        JZ      r1, t5_idle         ; 30 all N bits sent: field stays on
        SHL     r0                  ; 31 carry <- next bit
        JZ      r0, t5_fetch        ; 32 that was the sentinel: next byte
        JMP     t5_bit              ; 33
t5_fetch:
        HOST_RX r0                  ; 34
        SETC    1                   ; 35
        SHLC    r0                  ; 36 carry <- MSB, sentinel in
        JMP     t5_bit              ; 37
