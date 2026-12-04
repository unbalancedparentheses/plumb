; Plumb TI HDQ host (bq27xxx fuel gauges), one register read or write per command, 50 MHz.
; One open-drain pad, uio[0] (lane 2 pin 0): outPin[0] = 0, outOe[0] = 1 pulls HDQ low.
;
; Host protocol (HOST_RX): a command byte, bit 7 = 1 for a write, bits 6..0 = register address;
; for a write, then the data byte. A read publishes the register value with HOST_TX.
; Frame: break, recovery, the command byte LSB first, then either the data byte from the host
; (write) or 8 bits from the device (read), then a pause before the next command.
;
; Timing, in 20 ns cycles (TI bq27Z561-R2 datasheet, HDQ timing; other bq27 parts agree):
;   break        10,042 cycles = 200.8 us low      (tB >= 190 us)
;   recovery      2,514 cycles = 50.3 us high      (tBR >= 40 us)
;   host bit     10,000 cycles = 200 us cycle      (tCYCH >= 190 us)
;                1: low 1,000 cycles = 20 us       (tHW1 0.5..50 us)
;                0: low 5,750 cycles = 115 us      (tHW0 86..145 us)
;   device bit   each falling edge, sampled 3,250 cycles = 65 us later: still low = 0
;                (device tDW1 32..50 us, tDW0 80..145 us)
;   pause        22,590 cycles = 451.8 us from the end of a command (the last read sample or
;                the end of the last written bit) to the next break: after a read that is
;                >= 250 us after the device's last bit cycle (tTRND >= 250 us, tCYCD <= 250 us)
; Not done: no timeout if the device does not answer a read (wait until a soft reset), no
; HDQ reset (tRST), and no checking of the device's bit cycle.
; Registers: r0 = byte being sent (inverted), r1 = bit count, r2 = delay loop / constants,
; r3 = command (later 0xFF = write data sent) / received byte.

        SETPIN  0x0, 0x1            ;  0 open drain: outPin[0] = 0
        SETOE   0x0, 0x1            ;  1 released
hdq_op:
        HOST_RX r0                  ;  2 command
        JC      hdq_go              ;  3
        JMP     hdq_op              ;  4
hdq_go:
        MOV     r3, r0              ;  5
        SETOE   0x1, 0x1            ;  6 t=0: break
        LDI     r2, 40              ;  7 t=1
hdq_brk:
        NOP     249                 ;  8 40 x 251: t=2..10041
        DJNZ    r2, hdq_brk         ;  9
        SETOE   0x0, 0x1            ; 10 t=10042: release (break 10,042 cycles)
        LDI     r2, 10              ; 11
hdq_rec:
        NOP     249                 ; 12 10 x 251
        DJNZ    r2, hdq_rec         ; 13
        NOT     r0                  ; 14 inverted: a 1 bit releases at 20 us
        LDI     r1, 8               ; 15
hdq_bit:
        SETOE   0x1, 0x1            ; 16 t=0: bit cycle starts, HDQ low
        LDI     r2, 3               ; 17 t=1
hdq_b1:
        NOP     249                 ; 18 3 x 251: t=2..754
        DJNZ    r2, hdq_b1          ; 19
        NOP     244                 ; 20 t=755..999
        OUTBIT  r0, 0, 0, 1, 0      ; 21 t=1000: release for a 1
        LDI     r2, 18              ; 22 t=1001
hdq_b2:
        NOP     249                 ; 23 18 x 251: t=1002..5519
        DJNZ    r2, hdq_b2          ; 24
        NOP     229                 ; 25 t=5520..5749
        SETOE   0x0, 0x1            ; 26 t=5750: release (end of a 0)
        LDI     r2, 16              ; 27 t=5751
hdq_b3:
        NOP     249                 ; 28 16 x 251: t=5752..9767
        DJNZ    r2, hdq_b3          ; 29
        NOP     230                 ; 30 t=9768..9998
        DJNZ    r1, hdq_bit         ; 31 t=9999 -> next bit at 10,000
hdq_post:
        LDI     r2, 0xFF            ; 32
        CMPEQ   r3, r2              ; 33 write data already sent?
        JC      hdq_pause           ; 34
        LDI     r2, 0x80            ; 35
        CMPLT   r3, r2              ; 36 read command?
        JC      hdq_read            ; 37
        HOST_RX r0                  ; 38 write: the data byte
        JC      hdq_wdata           ; 39
        JMP     hdq_post            ; 40
hdq_wdata:
        NOT     r0                  ; 41
        LDI     r3, 0xFF            ; 42
        LDI     r1, 8               ; 43
        JMP     hdq_bit             ; 44
hdq_read:
        LDI     r1, 8               ; 45
hdq_rbit:
        WAITPIN_FALL 0              ; 46 t=0: the device starts a bit
        LDI     r2, 12              ; 47 t=1
hdq_rw:
        NOP     249                 ; 48 12 x 251: t=2..3013
        DJNZ    r2, hdq_rw          ; 49
        NOP     235                 ; 50 t=3014..3249
        INBIT   r3, 0, 0, 0, 0      ; 51 t=3250: sample, LSB first
        DJNZ    r1, hdq_rbit        ; 52
        HOST_TX r3                  ; 53
hdq_pause:
        LDI     r2, 90              ; 54 pause: 90 x 251 cycles
hdq_tw:
        NOP     249                 ; 55
        DJNZ    r2, hdq_tw          ; 56
        JMP     hdq_op              ; 57
