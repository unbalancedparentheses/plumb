; Plumb NEC infrared remote transmitter, NEC timing at the 50 MHz design clock.
; outPin[0] = envelope, active low (what an IR receiver module such as a TSOP38238 outputs:
;             low while the 38 kHz carrier is on); wire it to a device's IR-receiver input.
; outPin[1] = the same envelope active high, to gate an external 38 kHz modulator / LED driver.
; No carrier is generated (see docs/CENSUS.md).
;
; Timing, in 20 ns cycles (unit T = 562.5 us = 28,125 cycles, all exact):
;   leader   mark 450,000 (9 ms = 16 T), space 225,000 (4.5 ms = 8 T)
;   bit 0    mark 28,125 (562.5 us), space 28,125 (562.5 us): 1.125 ms
;   bit 1    mark 28,125 (562.5 us), space 84,375 (1.6875 ms): 2.25 ms
;   stop     mark 28,125, then idle (space)
; Frame: leader, 32 bits LSB first, stop mark.
; Host protocol: queue the 4 frame bytes in the FIFO before or while the first is taken:
; address, ~address, command, ~command (extended NEC: address low, address high, command,
; ~command). The first byte starts the frame; the FIFO holds all four. The host spaces frames
; (NEC repeats every 108 ms).
; Registers: r0 = byte being sent, r1 = bits left in it, r2 = delay count, r3 = bits left.

        SETPIN  0x1, 0x3            ;  0 idle: envelope off (pin0 high, pin1 low)
        SETOE   0x3, 0x3            ;  1
nec_idle:
        HOST_RX r0                  ;  2 first frame byte
        JC      nec_lead            ;  3
        JMP     nec_idle            ;  4
nec_lead:
        SETPIN  0x2, 0x3            ;  5 t=0: leader mark
        LDI     r1, 8               ;  6 t=1
nec_lo:
        LDI     r2, 224             ;  7 8 x (1 + 224 x 251 + 1) = 449,808
nec_li:
        NOP     249                 ;  8
        DJNZ    r2, nec_li          ;  9
        DJNZ    r1, nec_lo          ; 10 last at t=449,809
        NOP     189                 ; 11 t=449,810..449,999
        SETPIN  0x1, 0x3            ; 12 t=450,000: leader space
        LDI     r1, 4               ; 13 t=450,001
nec_so:
        LDI     r2, 224             ; 14 4 x 56,226 = 224,904
nec_si:
        NOP     249                 ; 15
        DJNZ    r2, nec_si          ; 16
        DJNZ    r1, nec_so          ; 17 last at t=674,905
        NOP     90                  ; 18 t=674,906..674,996
        LDI     r3, 32              ; 19 t=674,997
        LDI     r1, 8               ; 20 t=674,998 (r0 already holds the first byte)
        JMP     nec_bit             ; 21 t=674,999 -> first bit at 675,000 (13.5 ms)

; Bit cell: mark at t=0, space at 28,125, next cell at 56,250 (0) or 112,500 (1).
nec_bit:
        SETPIN  0x2, 0x3            ; 22 t=0: mark
        JNZ     r1, nec_have        ; 23 t=1
        HOST_RX r0                  ; 24 t=2: next byte
        LDI     r1, 8               ; 25 t=3
        JMP     nec_cont            ; 26 t=4
nec_have:
        NOP     2                   ; 27 t=2..4
nec_cont:
        LDI     r2, 112             ; 28 t=5
nec_m:
        NOP     249                 ; 29 112 x 251 = 28,112: t=6..28,117
        DJNZ    r2, nec_m           ; 30
        NOP     3                   ; 31 t=28,118..28,121
        DEC     r1                  ; 32 t=28,122
        DEC     r3                  ; 33 t=28,123
        SHR     r0                  ; 34 t=28,124: carry <- bit (LSB first)
        SETPIN  0x1, 0x3            ; 35 t=28,125: space
        LDI     r2, 112             ; 36 t=28,126
nec_s:
        NOP     249                 ; 37 t=28,127..56,238
        DJNZ    r2, nec_s           ; 38
        JC      nec_one             ; 39 t=56,239
nec_z:
        JZ      r3, nec_stop        ; 40 t=56,240 (one: 112,490)
        NOP     7                   ; 41 t=56,241..56,248
        JMP     nec_bit             ; 42 t=56,249 -> next cell at 56,250
nec_one:
        LDI     r2, 224             ; 43 t=56,240
nec_s1:
        NOP     249                 ; 44 224 x 251 = 56,224: t=56,241..112,464
        DJNZ    r2, nec_s1          ; 45
        NOP     23                  ; 46 t=112,465..112,488
        JMP     nec_z               ; 47 t=112,489
nec_stop:
        NOP     8                   ; 48 9 cycles before the stop mark
        SETPIN  0x2, 0x3            ; 49 t=0: stop mark
        LDI     r2, 112             ; 50 t=1
nec_sm:
        NOP     249                 ; 51 t=2..28,113
        DJNZ    r2, nec_sm          ; 52
        NOP     10                  ; 53 t=28,114..28,124
        SETPIN  0x1, 0x3            ; 54 t=28,125: idle
        JMP     nec_idle            ; 55
