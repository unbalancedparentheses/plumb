; Plumb 4-bit Gray-code absolute encoder emulator, 50 MHz.
; outPin[3:0] = Gray code of a position counter (16 positions per turn), driven together
; with WRITE_PINS so all four lines change in the same cycle; exactly one line changes per step.
;
; Host protocol: one byte per move, bit 7 = direction (1 = up), bits 6..0 = number of steps.
; Step rate: one step per 1,000 cycles = 20 us (50,000 steps/s; 3,125 turns/s). Gray encoders
; have no wire timing spec; the reader only needs the code stable between steps.
; Registers: r0 = steps left, r1 = position (0..15), r2 = scratch, r3 = +1 or -1.

        LDI     r1, 0               ;  0 position 0
        LDI     r2, 0xF0            ;  1 Gray 0000, all four lines driven
        WRITE_PINS r2               ;  2
gc_idle:
        HOST_RX r0                  ;  3 next move
        JC      gc_go               ;  4
        JMP     gc_idle             ;  5
gc_go:
        LDI     r3, 1               ;  6 up
        SHL     r0                  ;  7 carry <- direction
        JC      gc_cnt              ;  8
        LDI     r3, 0xFF            ;  9 down (-1)
gc_cnt:
        SHR     r0                  ; 10 r0 = number of steps
        JZ      r0, gc_idle         ; 11
gc_step:
        ADD     r1, r3              ; 12 t=0: position +/- 1
        LDI     r2, 0x0F            ; 13 t=1
        AND     r1, r2              ; 14 t=2: modulo 16
        MOV     r2, r1              ; 15 t=3
        SHR     r2                  ; 16 t=4
        XOR     r2, r1              ; 17 t=5: Gray = p ^ (p >> 1)
        ADDI    r2, 0xF0            ; 18 t=6: output enables
        WRITE_PINS r2               ; 19 t=7: the code changes
        NOP     248                 ; 20 t=8..256
        NOP     248                 ; 21 t=257..505
        NOP     248                 ; 22 t=506..754
        NOP     243                 ; 23 t=755..998
        DJNZ    r0, gc_step         ; 24 t=999 -> next step 1,000 cycles later
        JMP     gc_idle             ; 25
