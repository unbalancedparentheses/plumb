; Blind trial: infrared remote-control transmitter (IRMP protocols), MODULATOR lane.
; Load on LANE 1, together with blind_ir_irmp.pasm on LANE 0. Interface:
; docs/blind-trial/ir_irmp/INTERFACE.md.
;
; Outputs (lane 1 logical pins, default crossbar):
;   pin 0 = uo_out[4]  demodulated signal as a TSOP-style receiver outputs it: low = mark
;   pin 1 = uo_out[5]  modulated carrier for an IR LED driver: high = LED on
;
; Plays units forever. A unit is K carrier periods of P cycles plus an 11-cycle handshake:
;   mode   K    P      unit (cycles)  carrier             r0 = P - 1211
;   NEC    21   1339   28130          37.34 kHz, 33 %     128
;   SIRC   24   1250   30011          40.00 kHz, 35 %      39
;   RC-5   32   1389   44459          36.00 kHz, 32 %     178
; At the start of a unit it pulses event 0. Lane 0 answers on the event bus 4 cycles later:
; bit 1 = mark, bits 3:2 = new mode (then the unit is a space), nothing = space.
; Every unit's first SETPIN comes exactly 10 cycles after its EVTOUT, mark or space, so
; every edge of the demodulated output falls on a unit boundary.
;
; Registers: r0 carrier-period trim (WAITR), r1 periods per unit, r2 period counter, r3 answer.

        .equ PV_NEC     128
        .equ K_NEC      21
        .equ PV_SIRC    39
        .equ K_SIRC     24
        .equ PV_RC5     178
        .equ K_RC5      32

        SETPIN  0x1, 0x3            ;  0 idle: demod high, carrier low
        SETOE   0x3, 0x3            ;  1
        LDI     r0, PV_NEC          ;  2 NEC mode after reset
        LDI     r1, K_NEC           ;  3
req:    EVTOUT  0x1                 ;  4 cycle c: request (on the bus at c+1)
        NOP     2                   ;  5 c+1..c+3
        READEVT                     ;  6 c+4: r3 = answer
        SHR     r3                  ;  7 bit 0 (always 0)
        SHR     r3                  ;  8 carry = mark, r3 = mode
        JC      mark                ;  9
        JZ      r3, space           ; 10
        SHR     r3                  ; 11 mode 1, 2 or 3
        JZ      r3, m_nec           ; 12
        JC      m_rc5               ; 13
        LDI     r0, PV_SIRC         ; 14
        LDI     r1, K_SIRC          ; 15
        JMP     space               ; 16
m_nec:  LDI     r0, PV_NEC          ; 17
        LDI     r1, K_NEC           ; 18
        JMP     space               ; 19
m_rc5:  LDI     r0, PV_RC5          ; 20
        LDI     r1, K_RC5           ; 21
space:  MOV     r2, r1              ; 22 (c+10 is the first SETPIN)
sp:     SETPIN  0x1, 0x3            ; 23 demod high, carrier low
        NOP     255                 ; 24 256
        NOP     183                 ; 25 184 (the mark loop's NOP 182 + carrier-off SETPIN)
        NOP     255                 ; 26
        NOP     255                 ; 27
        NOP     255                 ; 28
        WAITR   r0                  ; 29
        DJNZ    r2, sp              ; 30 period = 1211 + r0
        JMP     req                 ; 31
mark:   NOP                         ; 32 same length as the space path's JZ
        MOV     r2, r1              ; 33
mk:     SETPIN  0x2, 0x3            ; 34 demod low, carrier high
        NOP     255                 ; 35
        NOP     182                 ; 36 carrier high for 440 cycles
        SETPIN  0x0, 0x2            ; 37 carrier low
        NOP     255                 ; 38
        NOP     255                 ; 39
        NOP     255                 ; 40
        WAITR   r0                  ; 41
        DJNZ    r2, mk              ; 42 period = 1211 + r0
        JMP     req                 ; 43
