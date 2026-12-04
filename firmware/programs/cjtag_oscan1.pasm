; Plumb cJTAG (IEEE 1149.7) debug test system: two-wire TCKC/TMSC, activation from the
; 4-wire-compatible (standard) state into OScan1, and OScan1 scans.
; Lane 2 on the bidirectional pads: pin 0 = TCKC (output), pin 1 = TMSC (bidirectional).
;
; TCKC = 5 MHz: 10 cycles per TCKC period, low 5 (100 ns) then high 5. TCKC rests low between
; commands, and TMSC only changes while TCKC is low (a TMSC edge with TCKC high is an escape).
; The target samples TMSC on the rising edge of TCKC.
; OScan1 packet: three TCKC periods per TCK: nTDI (driven by this host, inverted TDI), TMS
; (driven by this host), TDO (driven by the target). This host releases TMSC 20 ns after the
; TCKC fall that starts the TDO period, samples it 80 ns after that fall (20 ns before the rise)
; and drives TMSC again 20 ns after the fall that ends it (the target lets go at that fall).
;
; Host protocol (HOST_RX, one command at a time, its bytes queued together):
;   0x80 | n, t      standard-mode walk: n (1..15) TCKC periods, TMSC = the bits of t, LSB first
;                    (4-wire-compatible: TCKC = TCK, TMSC = TMS). Used for the activation code.
;   0x40 | e         escape: TMSC is set to 1 with TCKC low, then TCKC is held high for e (1..8)
;                    TMSC edges, 5 cycles (100 ns) apart. e = 6..7 is a selection escape, 8 a
;                    reset escape.
;   n, s, d          OScan1 scan: n (1..8) packets with TMS = the bits of s and TDI = the bits
;                    of d, LSB first; the n TDO bits go LSB first into the top of r3, which is
;                    published with HOST_TX.
;
; Registers: r0 = TMS bits (or escape pattern), r1 = inverted TDI bits, r2 = count,
; r3 = scratch / TDO.

        SETPIN  0x0, 0x3            ;  0 TCKC low, TMSC 0
        SETOE   0x3, 0xF            ;  1 drive both
cj_idle:
        HOST_RX r2                  ;  2 command
        JC      cj_cmd              ;  3
        JMP     cj_idle             ;  4
cj_cmd:
        MOV     r3, r2              ;  5
        SHL     r3                  ;  6 carry = bit 7
        JC      cj_walk             ;  7
        SHL     r3                  ;  8 carry = bit 6
        JC      cj_esc              ;  9
cj_s:
        HOST_RX r0                  ; 10 s: TMS bits
        JC      cj_d                ; 11
        JMP     cj_s                ; 12
cj_d:
        HOST_RX r1                  ; 13 d: TDI bits
        JC      cj_scan             ; 14
        JMP     cj_d                ; 15
cj_scan:
        NOT     r1                  ; 16 nTDI
cj_pkt:
        SETPIN  0x0, 0x1            ; 17 t0: TCKC falls: nTDI period (ends the last TDO period)
        SETOE   0x2, 0x2            ; 18 t1: drive TMSC again
        OUTBIT  r1, 1, 0, 0, 0      ; 19 t2: TMSC = nTDI
        NOP     1                   ; 20 t3..t4
        SETPIN  0x1, 0x1            ; 21 t5: TCKC rises: nTDI sampled
        NOP     3                   ; 22 t6..t9
        SETPIN  0x0, 0x1            ; 23 t10: TCKC falls: TMS period
        OUTBIT  r0, 1, 2, 0, 0      ; 24 t11..t13: TMSC = TMS
        NOP     0                   ; 25 t14
        SETPIN  0x1, 0x1            ; 26 t15: TCKC rises: TMS sampled
        NOP     3                   ; 27 t16..t19
        SETPIN  0x0, 0x1            ; 28 t20: TCKC falls: TDO period, the target drives TMSC
        SETOE   0x0, 0x2            ; 29 t21: release TMSC
        NOP     1                   ; 30 t22..t23
        INBIT   r3, 1, 0, 0, 0      ; 31 t24: TDO, LSB first (in at bit 7)
        SETPIN  0x1, 0x1            ; 32 t25: TCKC rises: the TAP advances
        NOP     2                   ; 33 t26..t28
        DJNZ    r2, cj_pkt          ; 34 t29
        SETPIN  0x0, 0x1            ; 35 t30: TCKC falls: the target lets go
        SETOE   0x2, 0x2            ; 36 t31: drive TMSC again
        HOST_TX r3                  ; 37
        JMP     cj_idle             ; 38
cj_walk:
        LDI     r3, 0x0F            ; 39
        AND     r2, r3              ; 40 n
cj_t:
        HOST_RX r0                  ; 41 t
        JC      cj_wbit             ; 42
        JMP     cj_t                ; 43
cj_wbit:
        SETPIN  0x0, 0x1            ; 44 t0: TCKC falls
        OUTBIT  r0, 1, 2, 0, 0      ; 45 t1..t3: TMSC = next bit
        NOP     0                   ; 46 t4
        SETPIN  0x1, 0x1            ; 47 t5: TCKC rises
        NOP     2                   ; 48 t6..t8
        DJNZ    r2, cj_wbit         ; 49 t9
        JMP     cj_low              ; 50
cj_esc:
        LDI     r3, 0x0F            ; 51
        AND     r2, r3              ; 52 e
        SETPIN  0x2, 0x2            ; 53 TMSC = 1 (TCKC is low; a TAP in Test-Logic-Reset stays)
        LDI     r0, 0xAA            ; 54 TMSC pattern 0, 1, 0, 1, ...: an edge per bit
        SETPIN  0x1, 0x1            ; 55 TCKC rises and stays high
cj_edge:
        NOP     2                   ; 56
        OUTBIT  r0, 1, 0, 0, 0      ; 57 a TMSC edge, every 5 cycles
        DJNZ    r2, cj_edge         ; 58
        NOP     3                   ; 59
cj_low:
        SETPIN  0x0, 0x1            ; 60 TCKC falls: rest low
        JMP     cj_idle             ; 61
