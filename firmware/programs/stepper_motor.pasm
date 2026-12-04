; Plumb STEP/DIR stepper-driver controller (A4988 / DRV8825 / TMC2209 style), 50 MHz.
; outPin[0] = STEP (a step on each rising edge), outPin[1] = DIR (1 = forward).
;
; Host protocol: one byte per move, bit 7 = direction, bits 6..0 = number of steps (0 = none).
; Timing, in 20 ns cycles:
;   step period  5,000 cycles = 100 us (10,000 steps/s)
;   STEP high    250 cycles = 5 us   (DRV8825 >= 1.9 us, A4988 >= 1 us)
;   STEP low     4,750 cycles = 95 us (DRV8825 >= 1.9 us)
;   DIR setup    252 cycles = 5.04 us before the first rising STEP of a move (DRV8825 >= 650 ns);
;                DIR changes only 4,7xx cycles after the last rising edge of the previous move
;                (hold >= 650 ns).

        SETPIN  0x0, 0x3            ;  0 STEP = 0, DIR = 0 (before enabling: no glitch)
        SETOE   0x3, 0x3            ;  1
st_idle:
        HOST_RX r0                  ;  2 next move
        JC      st_go               ;  3
        JMP     st_idle             ;  4
st_go:
        SHL     r0                  ;  5 carry <- direction, r0 = count << 1
        JC      st_fwd              ;  6
        SETPIN  0x0, 0x2            ;  7 t=0: DIR = 0 (reverse)
        JMP     st_setup            ;  8
st_fwd:
        SETPIN  0x2, 0x2            ;  9 t=0: DIR = 1 (forward)
        NOP     0                   ; 10 t=1 (same length as the JMP above)
st_setup:
        SHR     r0                  ; 11 t=2: r0 = step count
        NOP     247                 ; 12 t=3..250: DIR setup time
        JZ      r0, st_idle         ; 13 t=251: no steps
st_step:
        SETPIN  0x1, 0x1            ; 14 t=0 (DIR setup 252 cycles on the first step): STEP rises
        NOP     248                 ; 15 t=1..249
        SETPIN  0x0, 0x1            ; 16 t=250: STEP falls (high 5 us)
        LDI     r1, 18              ; 17 t=251
st_low:
        NOP     249                 ; 18 18 x 251 cycles: t=252..4769
        DJNZ    r1, st_low          ; 19
        NOP     228                 ; 20 t=4770..4998
        DJNZ    r0, st_step         ; 21 t=4999 -> next rising edge at 5000
        JMP     st_idle             ; 22
