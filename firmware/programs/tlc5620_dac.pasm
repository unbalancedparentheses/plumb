; Plumb TI TLC5620 quad 8-bit DAC writer, CLK = 1 MHz at the 50 MHz design clock.
; Lane 2 on the bidirectional pads (all outputs): pin 0 = CLK (idle low), pin 1 = DATA,
; pin 2 = LOAD (idle high), pin 3 = LDAC (idle high: updates wait for an LDAC pulse).
;
; Timing, in 20 ns cycles: 11 bits per word (A1 A0 RNG D7..D0, MSB first), 50 cycles per bit
; (1 MHz, the TLC5620's maximum): CLK rises at t0, DATA changes at t1, CLK falls at t25 (the
; DAC shifts DATA in: 480 ns of setup, 520 ns of hold). Between the 3-bit and 8-bit halves CLK
; stays low a few cycles longer. LOAD falls 26 cycles (520 ns) after the last CLK fall and stays
; low 25 cycles (500 ns); an LDAC pulse is 25 cycles (500 ns) low.
; Host protocol (HOST_RX): a write is two bytes, b0 = A1 A0 RNG 0 0 0 0 0 then the 8-bit code
; (queue them together); b0 = 0x01 instead pulses LDAC (all four outputs update at once).
;
; Registers: r0 = out shift, r1 = bit count, r2 = scratch, r3 = 1 while sending the top 3 bits.

        SETPIN  0xC, 0xF            ;  0 CLK low, DATA low, LOAD high, LDAC high
        SETOE   0xF, 0xF            ;  1
dac_idle:
        HOST_RX r0                  ;  2 b0
        JC      dac_cmd             ;  3
        JMP     dac_idle            ;  4
dac_cmd:
        MOV     r2, r0              ;  5
        SHR     r2                  ;  6 carry = bit 0
        JC      dac_ldac            ;  7
        LDI     r3, 1               ;  8 first the 3 bits A1 A0 RNG
        LDI     r1, 3               ;  9
dac_bit:
        SETPIN  0x1, 0x1            ; 10 t0: CLK rises
        OUTBIT  r0, 1, 22, 0, 1     ; 11 t1..t23: DATA = next bit, MSB first
        NOP     0                   ; 12 t24
        SETPIN  0x0, 0x1            ; 13 t25: CLK falls, the DAC takes DATA
        NOP     22                  ; 14 t26..t48
        DJNZ    r1, dac_bit         ; 15 t49
        JZ      r3, dac_load        ; 16 t50: all 11 bits sent
        LDI     r3, 0               ; 17
dac_get:
        HOST_RX r0                  ; 18 the 8-bit code
        JC      dac_d8              ; 19
        JMP     dac_get             ; 20
dac_d8:
        LDI     r1, 8               ; 21
        JMP     dac_bit             ; 22
dac_load:
        SETPIN  0x0, 0x4            ; 23 t51: LOAD low, the word goes to its DAC register
        NOP     23                  ; 24
        SETPIN  0x4, 0x4            ; 25 t76: LOAD high (500 ns)
        JMP     dac_idle            ; 26
dac_ldac:
        SETPIN  0x0, 0x8            ; 27 LDAC low: all outputs update
        NOP     23                  ; 28
        SETPIN  0x8, 0x8            ; 29 LDAC high (500 ns)
        JMP     dac_idle            ; 30
