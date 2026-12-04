; Plumb open-drain I2C master: one byte write (START, 8 bits MSB first, ACK, STOP).
; Pins: uio[0] = SDA, uio[1] = SCL, open drain: outPin[1:0] = 00 always, outOe = 1 pulls the
; line low, outOe = 0 releases it to the external pull-up. The byte comes from HOST_RX; the
; ACK bit read in the ninth clock (0 = ACK, 1 = NACK) is published with HOST_TX.
;
; SCL rate: words 2 and 3 are the rate parameter, loaded into r2 and r3 at boot. With
; L = r2 and H = r3 (cycles of the 50 MHz design clock):
;   SCL low  = L + 20 (L + 19 for the first bit)     SCL period   = L + H + 22
;   SCL high = H + 2  (H + 3 for the ACK clock)       tHD;STA = tSU;STO = H + 2
;   tSU;DAT  = L + 2,  tHD;DAT = 17 or 18             tBUF (STOP to next START) >= L + 8
; Default, standard mode 100 kHz: L = 235, H = 243 -> period 500 cycles = 10.0 us,
;   tLOW 5.1 us (min 4.7), tHIGH 4.9 us (min 4.0), tHD;STA = tSU;STO 4.9 us (min 4.0),
;   tSU;DAT 4.74 us (min 0.25), tHD;DAT 0.34 us, tBUF 4.86 us (min 4.7).
; Fast mode 400 kHz: write LDI r2, 60 and LDI r3, 43 to words 2 and 3 -> period 125 cycles,
;   tLOW 1.6 us (min 1.3), tHIGH 0.9 us (min 0.6), tHD;STA = tSU;STO 0.9 us (min 0.6),
;   tBUF 1.36 us (min 1.3).
; SCL is not read back, so a slave that stretches the clock is not supported.

        SETPIN  0x0, 0x3            ;  0 open-drain outputs always drive 0 when OE=1
        SETOE   0x0, 0x3            ;  1 release SDA and SCL (bus idle)
        LDI     r2, 235             ;  2 L: SCL low wait   (rate parameter)
        LDI     r3, 243             ;  3 H: SCL high wait  (rate parameter)
i2c_wait:
        HOST_RX r0                  ;  4 byte to send
        JC      i2c_go              ;  5
        JMP     i2c_wait            ;  6

i2c_go:
        NOT     r0                  ;  7 open drain: bit 0 -> OE 1 (low), bit 1 -> OE 0 (high)
        LDI     r1, 8               ;  8
        SETOE   0x1, 0x1            ;  9 START: SDA low while SCL is high
        WAITR   r3                  ; 10 tHD;STA
        SETOE   0x2, 0x2            ; 11 SCL low
i2c_bit:
        NOP     15                  ; 12 hold SDA after SCL falls (tHD;DAT)
        OUTBIT  r0, 0, 0, 1, 1      ; 13 SDA <- next bit, MSB first
        WAITR   r2                  ; 14 rest of SCL low (tSU;DAT)
        SETOE   0x0, 0x2            ; 15 release SCL
        WAITR   r3                  ; 16 SCL high
        SETOE   0x2, 0x2            ; 17 SCL low
        DJNZ    r1, i2c_bit         ; 18
        NOP     15                  ; 19 hold
        SETOE   0x0, 0x1            ; 20 release SDA for the slave's ACK
        WAITR   r2                  ; 21
        SETOE   0x0, 0x2            ; 22 release SCL: ACK clock
        WAITR   r3                  ; 23
        INBIT   r0, 0, 0, 0, 1      ; 24 sample SDA: r0 = ACK bit (r0 is 0 after 8 shifts)
        SETOE   0x2, 0x2            ; 25 SCL low
        NOP     15                  ; 26 hold
        SETOE   0x1, 0x1            ; 27 SDA low, ready for STOP
        WAITR   r2                  ; 28
        SETOE   0x0, 0x2            ; 29 release SCL
        WAITR   r3                  ; 30 tSU;STO
        SETOE   0x0, 0x1            ; 31 release SDA while SCL is high: STOP
        WAITR   r2                  ; 32 bus free time (tBUF)
        HOST_TX r0                  ; 33 publish ACK (0) or NACK (1)
        JMP     i2c_wait            ; 34
