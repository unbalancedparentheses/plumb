; Plumb NES / Famicom console side: reads a standard controller (CD4021 shift register) with
; the console's own timing at the 50 MHz design clock.
; Lane 2 on the bidirectional pads: pin 0 = LATCH (to the pad's P/S), pin 1 = CLK (idle high),
; pin 2 = DATA from the pad (input; buttons are active low).
;
; Timing, in 20 ns cycles, as the NES does it:
;   LATCH high 600 cycles = 12 us (loads the 8 buttons), then low;
;   300 cycles = 6 us later the first CLK pulse; CLK low 6 us, high 6 us (12 us period), 8 pulses.
;   DATA is read 1 cycle before each CLK falls: A right after the latch, then one button after
;   each rising edge (the 4021 shifts on the rise), so 8 reads: A, B, Select, Start, Up, Down,
;   Left, Right, MSB first.
; Host protocol: any byte pushed with HOST_RX starts one read; the 8 button bits (A = bit 7,
; 0 = pressed) are published with HOST_TX.

        SETPIN  0x2, 0x3            ;  0 LATCH low, CLK high (idle)
        SETOE   0x3, 0x7            ;  1 drive LATCH and CLK; DATA is an input
nes_idle:
        HOST_RX r0                  ;  2 any byte: poll the pad
        JC      nes_poll            ;  3
        JMP     nes_idle            ;  4
nes_poll:
        SETPIN  0x1, 0x1            ;  5 t=0: LATCH high
        NOP     255                 ;  6 t=1..256
        NOP     255                 ;  7 t=257..512
        NOP     86                  ;  8 t=513..599
        SETPIN  0x0, 0x1            ;  9 t=600: LATCH low (12 us)
        NOP     255                 ; 10 t=601..856
        NOP     39                  ; 11 t=857..896
        LDI     r1, 8               ; 12 t=897
        LDI     r3, 0               ; 13 t=898
nes_bit:
        INBIT   r3, 2, 0, 0, 1      ; 14 t=899 + 600k: read the button, MSB first
        SETPIN  0x0, 0x2            ; 15 t=900 + 600k: CLK falls
        NOP     255                 ; 16
        NOP     42                  ; 17 low 300 cycles = 6 us
        SETPIN  0x2, 0x2            ; 18 t=1200 + 600k: CLK rises, the pad shifts
        NOP     255                 ; 19
        NOP     40                  ; 20
        DJNZ    r1, nes_bit         ; 21 high 300 cycles = 6 us
        HOST_TX r3                  ; 22 the 8 buttons
        JMP     nes_idle            ; 23
