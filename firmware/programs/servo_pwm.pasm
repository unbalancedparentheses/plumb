; Plumb RC servo PWM: four channels on lane 0 (outPin[3:0], uo_out[3:0]), 50 Hz frames.
;
; Frame: 1,000,000 cycles = 20.000 ms, split into 8 slots of 125,000 cycles (2.5 ms). Slot k
; (k = 0..3) carries the pulse of channel k, starting 11 cycles into the slot, so every
; channel's period is exactly 20.000 ms; slots 4..7 are idle (all low).
; Pulse width: 50,000 + 200 v cycles = 1.000 ms + 4 us x v, for v = 0..250 (1.000..2.000 ms);
; larger v is clamped to 250.
; Host protocol: at the start of each channel slot the program takes one byte v from the FIFO
; (four bytes per frame, channel 0 first). If none is there, that channel gets no pulse this
; frame (line held low). Queue a frame's 4 bytes up to 20 ms ahead (FIFO is 4 deep).
;
; Registers: r0 = v, r1 = loop count, r2 = scratch, r3 = slot bit (1, 2, 4, ..., 128).
; Every path through a slot is 125,000 cycles; the cycle counts are relative to the slot
; start S (the LDI at sv_slot).

        LDI     r2, 0xF0            ;  0
        WRITE_PINS r2               ;  1 all four low and driven
        LDI     r3, 1               ;  2 slot 0
sv_slot:
        LDI     r2, 16              ;  3 S+0
        CMPLT   r3, r2              ;  4 S+1: carry = channel slot (0..3)
        JC      sv_act              ;  5 S+2
        NOP     0                   ;  6 S+3: idle slot
        JMP     sv_none             ;  7 S+4
sv_act:
        HOST_RX r0                  ;  8 S+3: this channel's width
        JC      sv_have             ;  9 S+4
sv_none:                            ;    S+5: no pulse this slot
        LDI     r1, 100             ; 10 S+5
sv_n1k:
        NOP     249                 ; 11 100 x 1,000 cycles
        NOP     249                 ; 12
        NOP     249                 ; 13
        NOP     248                 ; 14
        DJNZ    r1, sv_n1k          ; 15 S+6..S+100,005
        NOP     206                 ; 16 S+100,006..S+100,212
        JMP     sv_adv              ; 17 S+100,213
sv_have:
        LDI     r2, 250             ; 18 S+5
        CMPLT   r2, r0              ; 19 S+6: carry = v > 250
        JC      sv_clamp            ; 20 S+7
        JMP     sv_go               ; 21 S+8
sv_clamp:
        LDI     r0, 250             ; 22 S+8
sv_go:
        LDI     r2, 0xF0            ; 23 S+9
        OR      r2, r3              ; 24 S+10
        WRITE_PINS r2               ; 25 S+11: channel high
        LDI     r1, 49              ; 26 S+12
sv_b1k:
        NOP     249                 ; 27 49 x 1,000 cycles
        NOP     249                 ; 28
        NOP     249                 ; 29
        NOP     248                 ; 30
        DJNZ    r1, sv_b1k          ; 31 S+13..S+49,012
        MOV     r1, r0              ; 32 S+49,013
        ADDI    r1, 1               ; 33 S+49,014: v + 1 (never 0)
sv_v:
        NOP     198                 ; 34 (v + 1) x 200 cycles
        DJNZ    r1, sv_v            ; 35 ends at E = S+49,214+200v
        NOP     255                 ; 36 E+1..E+795
        NOP     255                 ; 37
        NOP     255                 ; 38
        NOP     26                  ; 39
        LDI     r2, 0xF0            ; 40 E+796
        WRITE_PINS r2               ; 41 L = S+50,011+200v: low (high 50,000+200v)
        LDI     r1, 251             ; 42 L+1
        SUB     r1, r0              ; 43 L+2: 251 - v (>= 1)
sv_w:
        NOP     198                 ; 44 (251 - v) x 200 cycles
        DJNZ    r1, sv_w            ; 45 ends at F = S+100,213
sv_adv:
        SHL     r3                  ; 46 F+1 = S+100,214: next slot
        JC      sv_wrap             ; 47 F+2
        JMP     sv_tail             ; 48 F+3
sv_wrap:
        LDI     r3, 1               ; 49 F+3: after slot 7, slot 0
sv_tail:
        LDI     r1, 24              ; 50 F+4
sv_t1k:
        NOP     249                 ; 51 24 x 1,000 cycles
        NOP     249                 ; 52
        NOP     249                 ; 53
        NOP     248                 ; 54
        DJNZ    r1, sv_t1k          ; 55 F+5..F+24,004
        NOP     255                 ; 56 F+24,005..F+24,785
        NOP     255                 ; 57
        NOP     255                 ; 58
        NOP     12                  ; 59
        JMP     sv_slot             ; 60 F+24,786 -> next slot at S+125,000
