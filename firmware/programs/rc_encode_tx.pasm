; Plumb PT2262-style (PT2262 / SC5262 / HX2262) remote-control encoder at the 50 MHz design
; clock. outPin[0] = DOUT: idle low; to the data input of a 315/433 MHz OOK transmitter module.
;
; PT2262 code word: 12 tri-state bits A0..A11 and a sync bit, in units of the oscillator period
; alpha. Each bit is two pulses of 16 alpha; a pulse is short (high 4 alpha, low 12 alpha) or
; long (high 12 alpha, low 4 alpha): bit 0 = short short, bit 1 = long long, bit f (float) =
; short long. Sync: high 4 alpha, low 124 alpha.
; alpha is set by the encoder's oscillator resistor; here alpha = 2,510 cycles = 50.2 us
; (short pulse 200.8 us, long 602.4 us, bit 1.6064 ms, word 25.70 ms), chosen so 4 alpha is a
; whole number (40) of the 251-cycle delay loop. Pulse widths are exact multiples of alpha.
; Host protocol: 3 bytes = the 24 pulses of the word, MSB first, 0 = short, 1 = long (so bit 0
; = 00, 1 = 11, f = 01). The first byte starts the word; queue all three. One code word per
; request (a PT2262 repeats the word while a key is held; the host resends).
; Registers: r0 = pulse flags, r1 = pulses left, r2 = delay count, r3 = high-time loop count.

        SETPIN  0x0, 0x1            ;  0 idle low
        SETOE   0x1, 0x1            ;  1
pt_idle:
        HOST_RX r0                  ;  2 first byte starts a code word
        JC      pt_start            ;  3
        JMP     pt_idle             ;  4
pt_start:
        LDI     r1, 24              ;  5
        JMP     pt_pulse            ;  6

; Pulse: high at t=0 for (r3+1) x 251 cycles (4 or 12 alpha), then low for (159-r3) x 251
; (12 or 4 alpha); the next pulse rises at 160 x 251 = 40,160 cycles (16 alpha).
pt_pulse:
        LDI     r3, 39              ;  7 t=-4: short
        SHL     r0                  ;  8 t=-3: carry <- flag
        JC      pt_long             ;  9 t=-2
        JMP     pt_high             ; 10 t=-1
pt_long:
        LDI     r3, 119             ; 11 t=-1: long
pt_high:
        SETPIN  0x1, 0x1            ; 12 t=0: high
        MOV     r2, r3              ; 13 t=1
pt_hl:
        NOP     249                 ; 14 t=2..1+251 r3
        DJNZ    r2, pt_hl           ; 15
        NOP     248                 ; 16 249 cycles
        SETPIN  0x0, 0x1            ; 17 t=H=(r3+1) x 251: low (t'=0 below)
        LDI     r2, 158             ; 18 t'=1
        SUB     r2, r3              ; 19 t'=2: r2 = 158 - r3
pt_ll:
        NOP     249                 ; 20 t'=3..2+251 r2
        DJNZ    r2, pt_ll           ; 21
        DEC     r1                  ; 22 t'=251 r2+3
        JZ      r1, pt_sync         ; 23 +4
        LDI     r2, 7               ; 24 +5
        AND     r2, r1              ; 25 +6
        JNZ     r2, pt_keep         ; 26 +7: 8 pulses sent from this byte?
        HOST_RX r0                  ; 27 +8: next byte
        JMP     pt_join             ; 28 +9
pt_keep:
        NOP     1                   ; 29 +8..+9
pt_join:
        NOP     235                 ; 30 +10..+245
        JMP     pt_pulse            ; 31 +246 -> next rise at 251 (r2 + 1) = (159 - r3) x 251
pt_sync:
        NOP     245                 ; 32 +5..+250
        SETPIN  0x1, 0x1            ; 33 t=0: sync high
        LDI     r2, 39              ; 34 t=1
pt_sh:
        NOP     249                 ; 35 t=2..9,790
        DJNZ    r2, pt_sh           ; 36
        NOP     248                 ; 37 t=9,791..10,039
        SETPIN  0x0, 0x1            ; 38 t=10,040 (4 alpha): sync low
        LDI     r1, 5               ; 39 5 x (1 + 248 x 251 + 1) = 311,250 cycles
pt_so:
        LDI     r2, 248             ; 40 >= 124 alpha (311,240) before the next word
pt_si:
        NOP     249                 ; 41
        DJNZ    r2, pt_si           ; 42
        DJNZ    r1, pt_so           ; 43
        JMP     pt_idle             ; 44
