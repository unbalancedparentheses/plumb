; Plumb TI SDQ bus master (bq2023/bq2024 battery-pack ICs), byte-level link layer, 50 MHz.
; SDQ is TI's single-wire bus, 1-Wire compatible at standard speed (bq2023 datasheet, SDQ
; timing table). One open-drain pad, uio[0] (lane 2 pin 0): outPin[0] = 0, outOe[0] = 1 pulls
; SDQ low, 0 releases it to the pull-up.
;
; Host protocol (HOST_RX), one operation at a time; each publishes a result with HOST_TX:
;   0x00        reset: SDQ low 25,000 cycles (500 us; t(RSTL) >= 480 us), released, sampled
;               3,500 cycles (70 us) later (presence: t(PDH) 15..60 us, t(PDL) 60..240 us),
;               then released 482 us in all (t(RSTH) >= 300 us). HOST_TX bit 7 = SDQ level at
;               the sample: 0 = a device answered.
;   0x01, b     write byte b, LSB first.        HOST_TX = the bus level sampled in each slot.
;   0x02        read a byte, LSB first.         HOST_TX = the byte.
; Every bit is a 3,500-cycle slot (70 us; t(SLOT) 60..120 us): SDQ low 300 cycles (6 us;
; write-1/read low t(LOW1), t(LOWR) 1..15 us), or 3,200 cycles (64 us; t(LOW0) 60..120 us) for a
; written 0; sampled at 650 cycles (13 us; data valid until t(RDV) = 15 us); recovery 300
; cycles (6 us; t(REC) >= 1 us).
; Registers: r0 = byte to send (inverted: a 1 bit keeps SDQ low), r1 = op / bit count,
; r2 = delay loop, r3 = sampled bits.

        SETPIN  0x0, 0x1            ;  0 open drain: outPin[0] = 0
        SETOE   0x0, 0x1            ;  1 released
sdq_op:
        HOST_RX r1                  ;  2 operation
        JC      sdq_have            ;  3
        JMP     sdq_op              ;  4
sdq_have:
        JZ      r1, sdq_reset       ;  5 0x00
        DEC     r1                  ;  6
        JZ      r1, sdq_write       ;  7 0x01
        LDI     r0, 0               ;  8 0x02, read: release in every slot
        JMP     sdq_xfer            ;  9
sdq_write:
        HOST_RX r0                  ; 10 the byte to write
        JC      sdq_wr              ; 11
        JMP     sdq_write           ; 12
sdq_wr:
        NOT     r0                  ; 13 inverted: shifted into the output enable
sdq_xfer:
        LDI     r1, 8               ; 14
sdq_slot:
        SETOE   0x1, 0x1            ; 15 t=0: SDQ low
        NOP     255                 ; 16 t=1..256
        NOP     42                  ; 17 t=257..299
        OUTBIT  r0, 0, 63, 1, 0     ; 18 t=300: release for a 1 / read, keep low for a 0 (..363)
        NOP     255                 ; 19 t=364..619
        NOP     29                  ; 20 t=620..649
        INBIT   r3, 0, 63, 0, 0     ; 21 t=650: sample, LSB first (..713)
        LDI     r2, 9               ; 22 t=714
sdq_s0:
        NOP     249                 ; 23 9 x 251: t=715..2973
        DJNZ    r2, sdq_s0          ; 24
        NOP     225                 ; 25 t=2974..3199
        SETOE   0x0, 0x1            ; 26 t=3200: release (end of a written 0)
        NOP     255                 ; 27 t=3201..3456
        NOP     41                  ; 28 t=3457..3498
        DJNZ    r1, sdq_slot        ; 29 t=3499 -> next slot at 3,500
        HOST_TX r3                  ; 30
        JMP     sdq_op              ; 31
sdq_reset:
        SETOE   0x1, 0x1            ; 32 t=0: reset pulse
        LDI     r2, 99              ; 33 t=1
sdq_r0:
        NOP     249                 ; 34 99 x 251: t=2..24850
        DJNZ    r2, sdq_r0          ; 35
        NOP     148                 ; 36 t=24851..24999
        SETOE   0x0, 0x1            ; 37 t=25000: release (low 500 us)
        LDI     r2, 13              ; 38 t=25001
sdq_r1:
        NOP     249                 ; 39 13 x 251: t=25002..28264
        DJNZ    r2, sdq_r1          ; 40
        NOP     234                 ; 41 t=28265..28499
        INBIT   r3, 0, 0, 0, 0      ; 42 t=28500: presence sample into r3 bit 7
        HOST_TX r3                  ; 43
        LDI     r2, 81              ; 44
sdq_r2:
        NOP     249                 ; 45 81 x 251
        DJNZ    r2, sdq_r2          ; 46
        NOP     255                 ; 47
        NOP     8                   ; 48 released until t=49100 (482 us)
        JMP     sdq_op              ; 49
