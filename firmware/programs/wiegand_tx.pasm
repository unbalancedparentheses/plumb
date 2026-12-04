; Plumb Wiegand transmitter (card-reader side, SIA AC-01), open collector, 50 MHz.
; Two bidirectional pads: uio[0] = DATA0, uio[1] = DATA1 (lane 2 pins 0 and 1), each pulled up
; by the controller. outPin = 0 always; a bit is a low pulse on DATA0 (0) or DATA1 (1),
; made by enabling that pad's driver. The pads never drive high.
;
; Timing, in 20 ns cycles:
;   pulse width     2,500 cycles = 50 us   (SIA AC-01: 20..100 us)
;   pulse interval  25,000 cycles = 500 us (SIA AC-01: 200 us..20 ms), start to start
; Host protocol (HOST_RX): N, the number of bits (26 for H10301), then ceil(N/8) bytes holding
; the bits MSB first, parity bits included. The next byte is taken every 8 bits (stream frames
; longer than 3 bytes); a byte that is late aborts the frame.
; Registers: r0 = byte, r1 = bits left in the frame, r2 = delay loop, r3 = bits left in the byte.

        SETPIN  0x0, 0x3            ;  0 open collector: outPin = 0
        SETOE   0x0, 0x3            ;  1 both lines released (high)
wg_idle:
        HOST_RX r1                  ;  2 N
        JC      wg_first            ;  3
        JMP     wg_idle             ;  4
wg_first:
        HOST_RX r0                  ;  5 first byte
        JC      wg_go               ;  6
        JMP     wg_first            ;  7
wg_go:
        LDI     r3, 8               ;  8
wg_bit:
        SHL     r0                  ;  9 t=0: carry <- next bit
        JC      wg_one              ; 10 t=1
        SETOE   0x1, 0x1            ; 11 t=2: DATA0 low
        JMP     wg_held             ; 12 t=3
wg_one:
        SETOE   0x2, 0x2            ; 13 t=2: DATA1 low
        NOP     0                   ; 14 t=3
wg_held:
        LDI     r2, 9               ; 15 t=4
wg_pl:
        NOP     249                 ; 16 9 x 251: t=5..2263
        DJNZ    r2, wg_pl           ; 17
        NOP     237                 ; 18 t=2264..2501
        SETOE   0x0, 0x3            ; 19 t=2502: release (pulse 2,500 cycles = 50 us)
        LDI     r2, 89              ; 20 t=2503
wg_gap:
        NOP     249                 ; 21 89 x 251: t=2504..24842
        DJNZ    r2, wg_gap          ; 22
        NOP     148                 ; 23 t=24843..24991
        DEC     r1                  ; 24 t=24992: one bit sent
        JZ      r1, wg_idle         ; 25 t=24993: frame done
        DEC     r3                  ; 26 t=24994
        JZ      r3, wg_fetch        ; 27 t=24995
        NOP     2                   ; 28 t=24996..24998
        JMP     wg_bit              ; 29 t=24999 -> next bit at 25,000
wg_fetch:
        HOST_RX r0                  ; 30 t=24996: next byte
        JC      wg_more             ; 31 t=24997
        JMP     wg_idle             ; 32 late: abort the frame
wg_more:
        LDI     r3, 8               ; 33 t=24998
        JMP     wg_bit              ; 34 t=24999
