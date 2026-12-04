; Plumb CAN 2.0 (ISO 11898-1) frame transmitter, open drain, 500 kbit/s at 50 MHz.
; One bidirectional pad, uio[0] (lane 2 pin 0), to the TXD/RXD pair of a CAN transceiver or a
; wired-AND bus: outPin[0] = 0 always; dominant 0 = outOe[0] = 1, recessive 1 = outOe[0] = 0.
;
; Bit time: 100 cycles = 2.0 us (500 kbit/s). 500 kbit/s rather than 1 Mbit/s because it is the
; most common CAN rate, works with every CAN transceiver and with longer buses, and leaves the
; host link plenty of time to stream the frame bytes (a byte is at least 800 cycles here).
;
; Host protocol (HOST_RX, lane 2 FIFO):
;   1. N = number of bits from SOF to the last CRC bit, before stuffing (CAN 2.0A: 34 + 8*DLC,
;      2.0B: 54 + 8*DLC; at most 255).
;   2. ceil(N/8) bytes holding those N bits, MSB first. The first byte must be queued before
;      the frame starts; the rest are taken one per 8 bits (use streaming mode for long frames).
; The program sends the N bits with bit stuffing (a complementary bit after five equal bits,
; through the end of the CRC), then CRC delimiter (recessive), ACK slot (left recessive; a
; receiver drives it dominant), ACK delimiter, 7 recessive EOF bits and 3 bits of intermission:
; 13 recessive bit times. The bus level in the middle of the ACK slot is published with HOST_TX
; (0 = acknowledged, 1 = no ACK) and EVTOUT 2 pulses when the frame is done. If a frame byte is
; late the frame is aborted: the bus is released at once and the receivers see a stuff error.
; Not done: arbitration (the bus is not monitored while sending the identifier) and error frames.
;
; Registers: r0 = frame byte with a sentinel 1 below its remaining bits, r1 = bits left,
; r2 = equal bits still allowed before a stuff bit (4 after a change), r3 = previous bit (2 = none).

        SETPIN  0x0, 0x1            ;  0 open drain: outPin[0] = 0 always
        SETOE   0x0, 0x1            ;  1 bus idle: recessive

can_idle:
        HOST_RX r1                  ;  2 N, bits in the stuffed region
        JC      can_first           ;  3
        JMP     can_idle            ;  4
can_first:
        HOST_RX r0                  ;  5 first frame byte
        JC      can_start           ;  6
        JMP     can_first           ;  7
can_start:
        LDI     r3, 2               ;  8 no previous bit
        SETC    1                   ;  9
        SHLC    r0                  ; 10 carry <- SOF (MSB), sentinel 1 into bit 0

; Bit cell: the edge is at cycle 0, the next one at cycle 100.
tx_bit:
        JC      tx_one              ; 11 -1
        SETOE   0x1, 0x1            ; 12  0: dominant
        JZ      r3, z_same          ; 13  1: previous bit also 0?
        LDI     r3, 0               ; 14  2
        LDI     r2, 4               ; 15  3
        NOP     0                   ; 16  4
        JMP     upd                 ; 17  5
z_same:
        DEC     r2                  ; 18  2
        NOP     1                   ; 19  3..4
        JMP     upd                 ; 20  5
tx_one:
        SETOE   0x0, 0x1            ; 21  0: recessive
        DEC     r3                  ; 22  1: 0 if the previous bit was 1
        JZ      r3, o_same          ; 23  2
        LDI     r3, 1               ; 24  3
        LDI     r2, 4               ; 25  4
        JMP     upd                 ; 26  5
o_same:
        LDI     r3, 1               ; 27  3
        DEC     r2                  ; 28  4
        NOP     0                   ; 29  5
upd:
        DEC     r1                  ; 30  6: one frame bit sent
        JZ      r2, stuff           ; 31  7: five equal bits: stuff next
chk:
        JZ      r1, tail            ; 32  8: all N bits sent
        SHL     r0                  ; 33  9: carry <- next bit
        JZ      r0, fetch           ; 34 10: that was the sentinel: next byte
        NOP     86                  ; 35 11..97
        JMP     tx_bit              ; 36 98
fetch:
        HOST_RX r0                  ; 37 11
        JC      fetched             ; 38 12
        JMP     tail                ; 39 13: byte late: abort, release the bus
fetched:
        SETC    1                   ; 40 13
        SHLC    r0                  ; 41 14: carry <- MSB, sentinel in
        NOP     82                  ; 42 15..97
        JMP     tx_bit              ; 43 98
stuff:                              ;    8: next bit is the complement of r3
        INC     r1                  ; 44  8: a stuff bit is not a frame bit
        NOT     r3                  ; 45  9
        SHR     r3                  ; 46 10: carry <- NOT previous bit
        LDI     r3, 2               ; 47 11: so the stuff bit starts a new run
        NOP     85                  ; 48 12..97
        JMP     tx_bit              ; 49 98

tail:                               ;    9
        LDI     r0, 0               ; 50  9
        NOP     89                  ; 51 10..99
        SETOE   0x0, 0x1            ; 52 100: CRC delimiter, recessive from here on
        NOP     148                 ; 53 101..249
        INBIT   r0, 0, 0, 0, 1      ; 54 250: middle of the ACK slot, r0 = bus level
        LDI     r1, 12              ; 55 251
eof:
        NOP     98                  ; 56 ACK slot, ACK delimiter, EOF, intermission
        DJNZ    r1, eof             ; 57 12 x 100 cycles
        HOST_TX r0                  ; 58 0 = ACK seen
        EVTOUT  0x2                 ; 59 frame done
        JMP     can_idle            ; 60
