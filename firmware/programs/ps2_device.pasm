; Plumb PS/2 device (keyboard/mouse side), both directions, open collector, 50 MHz.
; uio[0] = CLK, uio[1] = DATA (lane 2 pins 0 and 1), pulled up by the host. outPin = 0
; always; a line is pulled low by enabling its driver. The device generates the clock in both
; directions.
;
; Timing, in 20 ns cycles (PS/2: clock 10..16.7 kHz, low and high 30..50 us each):
;   clock      4,000 cycles = 80 us (12.5 kHz): low 2,000 (40 us), high 2,000 (40 us)
;   device-to-host: DATA changes 1,000 cycles (20 us) after CLK rises and 1,000 before it falls
;                   (>= 5 us each); start, 8 data LSB first, odd parity, stop; the host reads on
;                   the falling edges.
;   host-to-device: when CLK is high and DATA low (request to send: the host held CLK low for
;                   >= 100 us, pulled DATA low and released CLK), the device clocks in 8 data
;                   bits, parity and stop, sampling DATA 9 cycles after each rising edge, then
;                   pulls DATA low 20 us before the 11th falling edge (ACK) and releases it 40 us
;                   after the 11th rising edge. The byte is published with HOST_TX.
; Bus checks: a byte is only sent while CLK and DATA are high; CLK is checked high after every
; release, and a host holding it low (inhibit) aborts the frame (the byte is dropped).
; Host protocol: HOST_RX bytes are sent to the host; received bytes are published with HOST_TX
; (the device logic, e.g. answering 0xFA, lives in the host program).
;
; Both directions share one 11-clock loop over the 16-bit shift register {r3:r0}: each clock
; rotates it right through carry, sending r0's low bit on DATA (1 = released) and shifting the
; DATA sample taken after the rising edge in at r3's top. To send, {r3:r0} holds start, data,
; parity and stop; to receive, ten 1s then the ACK 0, and the data bits end up in r3 and r0.

        SETPIN  0x0, 0x3            ;  0 open collector: outPin = 0
        SETOE   0x0, 0x3            ;  1 both lines released
ps_idle:
        INBIT   r2, 0, 0, 1, 0      ;  2 carry <- CLK
        JC      ps_clkhi            ;  3
        JMP     ps_idle             ;  4 CLK low: the host inhibits
ps_clkhi:
        INBIT   r2, 1, 0, 1, 0      ;  5 carry <- DATA
        JC      ps_poll             ;  6 bus idle
        LDI     r0, 0xFF            ;  7 request to send: receive. DATA released for 10
        LDI     r3, 0xFB            ;  8   clocks, low (ACK) on the 11th
        JMP     ps_go               ;  9
ps_poll:
        HOST_RX r0                  ; 10 a byte to send?
        JC      ps_tx               ; 11
        JMP     ps_idle             ; 12
ps_tx:
        MOV     r2, r0              ; 13
        LDI     r1, 8               ; 14
        LDI     r3, 1               ; 15 odd parity: 1 ^ d0 ^ ... ^ d7 in r3 bit 0
ps_par:
        XOR     r3, r2              ; 16
        SHR     r2                  ; 17
        DJNZ    r1, ps_par          ; 18
        LDI     r2, 1               ; 19
        AND     r3, r2              ; 20 r3 = P
        ADDI    r3, 2               ; 21 r3 = P | 2 (the 2 becomes the stop bit)
        SHL     r0                  ; 22 carry <- d7, r0 = data << 1 (start bit 0 at bit 0)
        SHLC    r3                  ; 23 r3 = stop << 2 | P << 1 | d7
ps_go:
        LDI     r1, 11              ; 24 11 clocks
ps_bit:                             ;    t=0
        SHRC    r3                  ; 25 t=0: last DATA sample in at r3[7]
        SHRC    r0                  ; 26 t=1: carry <- bit to put on DATA
        JC      ps_d1               ; 27 t=2
        SETOE   0x2, 0x2            ; 28 t=3: DATA low
        JMP     ps_dw               ; 29 t=4
ps_d1:
        SETOE   0x0, 0x2            ; 30 t=3: DATA released
        NOP     0                   ; 31 t=4
ps_dw:
        LDI     r2, 3               ; 32 t=5
ps_w1:
        NOP     249                 ; 33 3 x 251: t=6..758
        DJNZ    r2, ps_w1           ; 34
        NOP     243                 ; 35 t=759..1002
        SETOE   0x1, 0x1            ; 36 t=1003: CLK falls
        LDI     r2, 7               ; 37 t=1004
ps_w2:
        NOP     249                 ; 38 7 x 251: t=1005..2761
        DJNZ    r2, ps_w2           ; 39
        NOP     240                 ; 40 t=2762..3002
        SETOE   0x0, 0x1            ; 41 t=3003: CLK released (low 2,000 cycles)
        NOP     5                   ; 42 t=3004..3009
        INBIT   r2, 0, 0, 1, 0      ; 43 t=3010: carry <- CLK
        JC      ps_ok               ; 44 t=3011
        JMP     ps_rel              ; 45 held low by the host: abort
ps_ok:
        INBIT   r2, 1, 0, 1, 0      ; 46 t=3012: carry <- DATA sample
        LDI     r2, 3               ; 47 t=3013
ps_w3:
        NOP     249                 ; 48 3 x 251: t=3014..3766
        DJNZ    r2, ps_w3           ; 49
        NOP     231                 ; 50 t=3767..3998
        DJNZ    r1, ps_bit          ; 51 t=3999 -> next clock, CLK high 2,000 cycles
        JC      ps_idle             ; 52 last sample 1: that was our stop bit (sent)
        SHL     r0                  ; 53 received: data bits d1 d0 are r0[7:6],
        SHLC    r3                  ; 54   d7..d2 are r3[5:0]
        SHL     r0                  ; 55
        SHLC    r3                  ; 56 r3 = d7..d0
        HOST_TX r3                  ; 57
ps_rel:
        SETOE   0x0, 0x3            ; 58 release the ACK (or both lines after an abort)
        JMP     ps_idle             ; 59
