; Plumb Morse keyer (ITU-R M.1677-1 timing) at the 50 MHz design clock.
; outPin[0] = key: 1 = key down (tone / carrier on).
;
; ITU-R M.1677-1: a dash is 3 dots; the space inside a letter is 1 dot, between letters 3, between
; words 7. The dot (unit) is U ms: words 23 and 31 are `LDI r3, U`, U = 60 by default (20 words
; per minute by PARIS timing, 1.2 s / WPM); a host patches them for other speeds (U = 1..255:
; 1,200 to 4.7 WPM). Each unit is U x 50,000 + 2 cycles; each element adds at most 8 cycles.
; Host protocol: 2-bit codes, 4 per byte, MSB first: 01 = dot, 10 = dash (each followed by the
; 1-unit element space), 11 = end of letter (2 more units: a 3-unit space), 00 = end of word
; (6 more units: 7). The host maps characters to codes; send as many bytes as needed (the FIFO
; is refilled while the long elements are keyed). The message ends when the FIFO is empty.
; Registers: r0 = codes with a 1 below them (0 = take the next byte), r1 = units left,
; r2, r3 = delay counts.

        SETPIN  0x0, 0x1            ;  0 key up
        SETOE   0x1, 0x1            ;  1
mo_idle:
        HOST_RX r0                  ;  2
        JC      mo_go               ;  3
        JMP     mo_idle             ;  4
mo_go:
        SETC    1                   ;  5
        SHLC    r0                  ;  6 carry <- first bit, a 1 below the rest
mo_code:
        JC      mo_1x               ;  7
        SHL     r0                  ;  8 second bit
        JC      mo_dot              ;  9
        LDI     r1, 5               ; 10 00: end of word, 5 + 1 more units up
        JMP     mo_up               ; 11
mo_dot:
        LDI     r1, 1               ; 12 01: dot
        JMP     mo_down             ; 13
mo_1x:
        SHL     r0                  ; 14 second bit
        JC      mo_let              ; 15
        LDI     r1, 3               ; 16 10: dash
        JMP     mo_down             ; 17
mo_let:
        LDI     r1, 1               ; 18 11: end of letter, 1 + 1 more units up
        JMP     mo_up               ; 19
mo_down:
        SETPIN  0x1, 0x1            ; 20 key down
        JMP     mo_dly              ; 21
mo_up:
        SETPIN  0x0, 0x1            ; 22 key up
mo_dly:
        LDI     r3, 60              ; 23 U ms per unit (patched for other speeds)
mo_ms:
        LDI     r2, 199             ; 24 1 ms: 1 + 199 x 251 + 49 + 1 = 50,000 cycles
mo_in:
        NOP     249                 ; 25
        DJNZ    r2, mo_in           ; 26
        NOP     48                  ; 27
        DJNZ    r3, mo_ms           ; 28
        DJNZ    r1, mo_dly          ; 29 r1 units
        SETPIN  0x0, 0x1            ; 30 key up: the 1-unit element space
        LDI     r3, 60              ; 31 U (patched with word 23)
mo_ms2:
        LDI     r2, 199             ; 32
mo_in2:
        NOP     249                 ; 33
        DJNZ    r2, mo_in2          ; 34
        NOP     48                  ; 35
        DJNZ    r3, mo_ms2          ; 36
        SHL     r0                  ; 37 carry <- first bit of the next code
        JNZ     r0, mo_code         ; 38 not the marker
        HOST_RX r0                  ; 39 next byte
        JC      mo_more             ; 40
        JMP     mo_idle             ; 41 message done, key up
mo_more:
        SETC    1                   ; 42
        SHLC    r0                  ; 43
        JMP     mo_code             ; 44
