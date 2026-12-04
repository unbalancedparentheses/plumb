; Plumb JTAG (IEEE 1149.1) host, TCK = 5 MHz at the 50 MHz design clock.
; Lane 2 on the bidirectional pads: pin 0 = TCK, pin 1 = TMS, pin 2 = TDI (outputs),
; pin 3 = TDO (input from the TAP).
;
; Bit timing, in 20 ns cycles: 10 cycles = 200 ns per TCK (5 MHz). TCK falls at t0; TMS/TDI
; change at t1..t2 (the TAP sampled them on the previous rise: >= 20 ns of hold); TDO (which the
; TAP changes on the falling edge) is sampled at t4, just before TCK rises at t5 (60 ns of
; setup for TMS/TDI, 80 ns after the fall for TDO). TCK is high 5 cycles (100 ns), low 5.
; TCK is static between commands (JTAG has no minimum clock rate).
;
; Host protocol (HOST_RX, one command at a time, its bytes queued together):
;   0x80 | n, t     TMS walk: n (1..8) TCK cycles with TMS = the bits of t, LSB first
;   c, s, d         scan in the current Shift-IR/Shift-DR state: s bits with TDI = 1 whose
;                   TDO is discarded, then c bits (1..8) with TDI = the bits of d, LSB first,
;                   capturing TDO LSB first into the top c bits of r3; TMS = 1 on the very last
;                   bit (to Exit1). r3 is published with HOST_TX.
; With s = 8k a 32-bit register (IDCODE) is read 8 bits per scan: the host reads HOST_TX after
; each scan, with the TAP back in Run-Test/Idle, so the capture stays in one piece per scan.
;
; Registers: r0 = TMS or TDI bits, r1 = bit count, r2 = c, r3 = TDO.

        SETPIN  0x1, 0x7            ;  0 TCK high, TMS 0, TDI 0
        SETOE   0x7, 0xF            ;  1 drive TCK, TMS, TDI; TDO is an input
jt_idle:
        HOST_RX r1                  ;  2 command
        JC      jt_cmd              ;  3
        JMP     jt_idle             ;  4
jt_cmd:
        HOST_RX r0                  ;  5 t, or s
        JC      jt_got              ;  6
        JMP     jt_cmd              ;  7
jt_got:
        MOV     r2, r1              ;  8
        SHL     r2                  ;  9 carry = bit 7
        JC      jt_walk             ; 10
        MOV     r2, r1              ; 11 c
        MOV     r1, r0              ; 12 s
jt_d:
        HOST_RX r0                  ; 13 d
        JC      jt_scan             ; 14
        JMP     jt_d                ; 15
jt_scan:
        SETPIN  0x4, 0x6            ; 16 TMS 0, TDI 1 for the skipped bits
        JZ      r1, jt_cap          ; 17
jt_skip:
        SETPIN  0x0, 0x1            ; 18 t0: TCK falls
        NOP     3                   ; 19 t1..t4
        SETPIN  0x1, 0x1            ; 20 t5: TCK rises
        NOP     2                   ; 21 t6..t8
        DJNZ    r1, jt_skip         ; 22 t9
jt_cap:
        MOV     r1, r2              ; 23
        DEC     r1                  ; 24 all but the last bit
        JZ      r1, jt_last         ; 25
jt_cbit:
        SETPIN  0x0, 0x1            ; 26 t0: TCK falls
        OUTBIT  r0, 2, 1, 0, 0      ; 27 t1..t2: TDI = next bit, LSB first
        NOP     0                   ; 28 t3
        INBIT   r3, 3, 0, 0, 0      ; 29 t4: TDO, LSB first (in at bit 7)
        SETPIN  0x1, 0x1            ; 30 t5: TCK rises
        NOP     2                   ; 31 t6..t8
        DJNZ    r1, jt_cbit         ; 32 t9
jt_last:
        SETPIN  0x0, 0x1            ; 33 t0: TCK falls
        OUTBIT  r0, 2, 0, 0, 0      ; 34 t1: TDI = last bit
        SETPIN  0x2, 0x2            ; 35 t2: TMS = 1 (leave Shift)
        NOP     0                   ; 36 t3
        INBIT   r3, 3, 0, 0, 0      ; 37 t4
        SETPIN  0x1, 0x1            ; 38 t5: TCK rises: Exit1
        HOST_TX r3                  ; 39 the c TDO bits, in the top of r3
        JMP     jt_idle             ; 40
jt_walk:
        LDI     r2, 0x0F            ; 41
        AND     r1, r2              ; 42 n
jt_wbit:
        SETPIN  0x0, 0x1            ; 43 t0: TCK falls
        OUTBIT  r0, 1, 2, 0, 0      ; 44 t1..t3: TMS = next bit, LSB first
        NOP     0                   ; 45 t4
        SETPIN  0x1, 0x1            ; 46 t5: TCK rises, the TAP moves
        NOP     2                   ; 47 t6..t8
        DJNZ    r1, jt_wbit         ; 48 t9
        JMP     jt_idle             ; 49
