; Plumb CAN FD (ISO 11898-1:2015) frame transmitter with bit-rate switch, open drain:
; 500 kbit/s arbitration phase, 2 Mbit/s data phase, sample point 80 % in both.
; One bidirectional pad, uio[0] (lane 2 pin 0), to the TXD/RXD pair of a CAN FD transceiver or a
; wired-AND bus: outPin[0] = 0 always; dominant 0 = outOe[0] = 1, recessive 1 = outOe[0] = 0.
;
; Bit times (50 MHz): nominal 100 cycles (2.0 us), data 25 cycles (500 ns).
;   BRS bit: 85 cycles = nominal time up to its sample point (80) + data-phase phase segment 2 (5);
;   the data phase starts at the BRS sample point.
;   CRC delimiter: 40 cycles = data time up to its sample point (20) + nominal phase segment 2 (20);
;   the nominal rate is back from the delimiter's sample point.
;
; The host pre-computes the bit stream (the program does not stuff, count or CRC):
;   1. N_a = bits from SOF to the reserved bit after FDF (with dynamic stuff bits), then
;      ceil(N_a/8) bytes of them, MSB first. These go out at 100 cycles per bit.
;   2. The program sends BRS (recessive, 85 cycles).
;   3. N_f = bits from ESI to the last CRC bit (dynamic stuff bits through the data field, then
;      the CRC field: fixed stuff bits, stuff count + parity, CRC-17 or CRC-21), then
;      ceil(N_f/8) bytes, MSB first; 25 cycles per bit. N_f and its first byte must be queued
;      before BRS ends, every later byte within 8 data bits of the previous one.
;   4. The program sends the CRC delimiter (40 cycles) and stays recessive through ACK slot,
;      ACK delimiter, EOF and intermission (12 nominal bits), samples the bus at the ACK slot's
;      sample point and publishes it (HOST_TX: 0x00 = acknowledged, 0x80 = no ACK).
; A frame byte that comes late is not detected: the frame goes out wrong (the receivers see a
; stuff or CRC error). Not done: arbitration (the bus is not monitored), error frames.
;
; Registers: r0 = frame byte with a sentinel 1 below its remaining bits, r1 = bits left in the
; segment, r2 = wait counter, r3 = W, the wait per bit: bit time = 12 + W cycles.

        SETPIN  0x0, 0x1            ;  0 open drain: outPin[0] = 0 always
        SETOE   0x0, 0x1            ;  1 recessive
cf_idle:
        HOST_RX r1                  ;  2 N_a
        JC      cf_start            ;  3
        JMP     cf_idle             ;  4
cf_start:
        LDI     r3, 88              ;  5 nominal: 12 + 88 = 100 cycles
cf_first:
        HOST_RX r0                  ;  6 first byte
        JC      cf_go               ;  7
        JMP     cf_first            ;  8
cf_go:
        SETC    1                   ;  9
        SHLC    r0                  ; 10 carry = SOF, sentinel 1 into bit 0
cf_bit:
        JC      cf_rec              ; 11 c0
        SETOE   0x1, 0x1            ; 12 c1: dominant
        JMP     cf_com              ; 13 c2
cf_rec:
        SETOE   0x0, 0x1            ; 14 c1: recessive
        NOP     0                   ; 15 c2
cf_com:
        MOV     r2, r3              ; 16 c3
cf_wait:
        DJNZ    r2, cf_wait         ; 17 c4 .. c3+W
        DEC     r1                  ; 18 c4+W
        JZ      r1, cf_seg          ; 19 c5+W
        SHL     r0                  ; 20 c6+W: carry = next bit; r0 = 0 when it was the sentinel
        JZ      r0, cf_load         ; 21 c7+W
        NOP     2                   ; 22 c8+W .. c10+W
        JMP     cf_bit              ; 23 c11+W -> next bit at c12+W
cf_load:
        HOST_RX r0                  ; 24 c8+W
        SETC    1                   ; 25
        SHLC    r0                  ; 26
        JMP     cf_bit              ; 27 c11+W
cf_seg:
        LDI     r2, 88              ; 28 c6+W
        CMPEQ   r3, r2              ; 29 c7+W: carry = end of the arbitration phase
        NOP     4                   ; 30 c8+W .. c12+W
        SETOE   0x0, 0x1            ; 31 c13+W = one bit after the last edge: BRS or CRC delim
        JC      cf_brs              ; 32
        LDI     r0, 0               ; 33 CRC delimiter at d0 (= c26 of the last data bit)
        NOP     116                 ; 34 d3 .. d119
        INBIT   r0, 0, 0, 0, 0      ; 35 d120: ACK slot sample point (40 + 80): bus -> bit 7
        HOST_TX r0                  ; 36 d121
        LDI     r2, 5               ; 37
cf_ifs:
        NOP     222                 ; 38 5 x 224 cycles: idle until d1243 >= 40 + 12 x 100
        DJNZ    r2, cf_ifs          ; 39
        JMP     cf_idle             ; 40
cf_brs:
        HOST_RX r1                  ; 41 b2 (BRS edge at b0): N_f
        HOST_RX r0                  ; 42 b3: first data-phase byte
        SETC    1                   ; 43 b4
        SHLC    r0                  ; 44 b5
        LDI     r3, 13              ; 45 b6: data phase: 12 + 13 = 25 cycles
        NOP     75                  ; 46 b7 .. b82
        JMP     cf_bit              ; 47 b83 -> ESI edge at b85
