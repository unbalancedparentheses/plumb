; Plumb SENT transmitter (SAE J2716, Single Edge Nibble Transmission), fast channel.
; outPin[0] = SENT output (idle high; a sensor's open-drain driver or a buffer in real use).
;
; Clock tick: 150 cycles = 3.00 us (the J2716 nominal tick; transmitters must be within +/-20 %).
; Every pulse starts with a falling edge, is low for 5 ticks (750 cycles; J2716: >= 4) and high
; for the rest; the pulse length is measured falling edge to falling edge and is exact here:
;   sync/calibration pulse 56 ticks (168 us), then 8 nibble pulses of 12 + value ticks
;   (status, data 1..6, CRC; 36..81 us).
; Frames go back to back while the host keeps up. When there is no next frame, the program sends
; filler pulses of 262 ticks (786 us) until there is: a receiver only starts a frame on a 56-tick
; sync pulse, so it ignores them, and the last CRC pulse is still ended by a falling edge.
;
; Host protocol: 4 bytes per frame, two nibbles each, first nibble in the high half:
;   status, D1 | D2, D3 | D4, D5 | D6, CRC. The host computes the CRC nibble (J2716 CRC-4, seed
;   0101, x^4 + x^3 + x^2 + 1 over the six data nibbles, augmented with a zero nibble). The four
; bytes of a frame must be queued when its sync pulse starts (bytes 2..4 are read during it).
;
; Registers: r0 = byte being sent (next nibble in the high half), r1 = scratch, r2 = high time
; of the current pulse in ticks - 1 (pulse length - 6), r3 = nibble pulses left in the frame.

        SETPIN  0x1, 0x1            ;  0 idle high (before enabling)
        SETOE   0x1, 0x1            ;  1
sent_idle:
        HOST_RX r0                  ;  2 first byte of the first frame
        JC      sent_go             ;  3
        JMP     sent_idle           ;  4
sent_go:
        LDI     r2, 50              ;  5 sync: 56 ticks
        LDI     r3, 8               ;  6
sent_pulse:
        SETPIN  0x0, 0x1            ;  7 t0: falling edge, start of a pulse
        LDI     r1, 2               ;  8 t1
sent_lo:
        NOP     249                 ;  9 2 x 251 cycles
        DJNZ    r1, sent_lo         ; 10 t2..503
        NOP     245                 ; 11 t504..749
        SETPIN  0x1, 0x1            ; 12 t750: rising edge after 5 ticks low
sent_tick:
        NOP     148                 ; 13 r2 x 150 cycles
        DJNZ    r2, sent_tick       ; 14 t751..750 + 150 r2
                                    ;    149 cycles p0..p148 to set up the next pulse; the next
                                    ;    falling edge then comes at t0 + 150 (r2 + 6) exactly
        JZ      r3, sent_fend       ; 15 p0: CRC pulse sent?
        MOV     r2, r0              ; 16 p1: next nibble = high half of r0
        SHR     r2                  ; 17 p2
        SHR     r2                  ; 18 p3
        SHR     r2                  ; 19 p4
        SHR     r2                  ; 20 p5
        ADDI    r2, 6               ; 21 p6: 12 + nibble ticks - 6
        SHL     r0                  ; 22 p7
        SHL     r0                  ; 23 p8
        SHL     r0                  ; 24 p9
        SHL     r0                  ; 25 p10: next nibble into the high half
        DEC     r3                  ; 26 p11
        MOV     r1, r3              ; 27 p12
        SHR     r1                  ; 28 p13: carry = r3 odd
        JC      sent_skip1          ; 29 p14: odd: the low nibble of this byte is next
        JZ      r3, sent_skip2      ; 30 p15: frame done
        HOST_RX r0                  ; 31 p16: next byte of the frame
        JMP     sent_join           ; 32 p17
sent_skip1:
        NOP     0                   ; 33 p15
sent_skip2:
        NOP     1                   ; 34 p16..17
sent_join:
        NOP     129                 ; 35 p18..147
        JMP     sent_pulse          ; 36 p148
sent_fend:
        HOST_RX r0                  ; 37 p1: next frame?
        JC      sent_sync           ; 38 p2
        LDI     r2, 0               ; 39 p3: no: a 262-tick filler pulse (256 loop ticks)
        NOP     143                 ; 40 p4..147
        JMP     sent_pulse          ; 41 p148
sent_sync:
        LDI     r2, 50              ; 42 p3: sync, 56 ticks
        LDI     r3, 8               ; 43 p4
        NOP     142                 ; 44 p5..147
        JMP     sent_pulse          ; 45 p148
