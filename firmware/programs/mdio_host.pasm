; Plumb MDIO station management (STA), IEEE 802.3 clause 22, MDC = 2.5 MHz at 50 MHz.
; Lane 2 on the bidirectional pads: pin 0 = MDIO (driven by the STA or released; needs the
; standard pull-up), pin 1 = MDC.
;
; Bit timing, in 20 ns cycles: 20 cycles = 400 ns per bit (2.5 MHz, the clause 22 maximum),
; MDC low 10 cycles then high 10 (200 ns each, >= 160 ns). Between bytes MDC stays high 5
; cycles longer (bit 500 ns). The STA changes MDIO 1 cycle after MDC falls (180 ns of setup,
; 220 ns of hold; >= 10 ns each). Read data is sampled 1 cycle before MDC rises, i.e. 380 ns
; after the previous rise (the PHY's clock-to-output delay is at most 300 ns).
;
; Host protocol (HOST_RX): a frame is 2 bytes for a read, 4 for a write, queued together:
;   b0 = 0 1 OP1 OP0 PHYAD4..PHYAD1     (ST = 01; OP = 10 read, 01 write)
;   b1 = PHYAD0 REGAD4..REGAD0 1 0      (the 1 0 is the write turnaround; ignored for a read)
;   write: data high byte, data low byte
; The program sends 32 preamble ones, then the frame. For a read it releases MDIO after REGAD0
; for the turnaround, clocks in 18 bits (TA and 16 data bits) and publishes the data high
; byte with HOST_TX; the next byte the host pushes (any value) publishes the low byte.
;
; Registers: r0 = out shift / data high, r1 = bit count, r2 = read flag, r3 = bytes left / in.

        SETPIN  0x1, 0x3            ;  0 MDIO latch 1, MDC low
        SETOE   0x2, 0x3            ;  1 drive MDC; MDIO released (idle, pulled up)
md_idle:
        HOST_RX r0                  ;  2 b0
        JC      md_frame            ;  3
        JMP     md_idle             ;  4
md_frame:
        LDI     r2, 0x20            ;  5 OP1: read?
        AND     r2, r0              ;  6
        LDI     r3, 4               ;  7 write: 4 bytes
        JZ      r2, md_pre0         ;  8
        LDI     r3, 2               ;  9 read: 2 bytes
md_pre0:
        SETPIN  0x1, 0x1            ; 10 MDIO latch 1 (the last frame may have left a 0)
        SETOE   0x3, 0x3            ; 11 drive MDIO (1)
        LDI     r1, 32              ; 12
md_pre:
        SETPIN  0x0, 0x2            ; 13 t0: MDC low
        NOP     8                   ; 14 t1..t9
        SETPIN  0x2, 0x2            ; 15 t10: MDC high
        NOP     7                   ; 16 t11..t18
        DJNZ    r1, md_pre          ; 17 t19
        LDI     r1, 8               ; 18 b0: 8 bits
md_obit:
        SETPIN  0x0, 0x2            ; 19 t0: MDC low
        OUTBIT  r0, 0, 7, 0, 1      ; 20 t1..t8: MDIO = next bit, MSB first
        NOP     0                   ; 21 t9
        SETPIN  0x2, 0x2            ; 22 t10: MDC high, the PHY samples
        NOP     7                   ; 23 t11..t18
        DJNZ    r1, md_obit         ; 24 t19
        DEC     r3                  ; 25 byte done
        JZ      r3, md_odone        ; 26
        HOST_RX r0                  ; 27 next byte (queued with the frame)
        LDI     r1, 8               ; 28
        JZ      r2, md_obit         ; 29 write: 8 bits
        LDI     r1, 6               ; 30 read: b1 has 6 address bits
        JMP     md_obit             ; 31
md_odone:
        JNZ     r2, md_rd           ; 32
        SETPIN  0x0, 0x2            ; 33 write done: MDC low
        SETOE   0x0, 0x1            ; 34 release MDIO
        JMP     md_idle             ; 35
md_rd:
        SETOE   0x0, 0x1            ; 36 release MDIO for the turnaround (MDC still high)
        LDI     r1, 10              ; 37 TA (2) + data high byte (8)
md_rbit:
        SETPIN  0x0, 0x2            ; 38 t0: MDC low
        NOP     7                   ; 39 t1..t8
        INBIT   r3, 0, 0, 0, 1      ; 40 t9: sample MDIO, MSB first
        SETPIN  0x2, 0x2            ; 41 t10: MDC high
        NOP     7                   ; 42 t11..t18
        DJNZ    r1, md_rbit         ; 43 t19
        JZ      r2, md_rdone        ; 44
        MOV     r0, r3              ; 45 data high byte
        LDI     r2, 0               ; 46
        LDI     r1, 8               ; 47 data low byte
        JMP     md_rbit             ; 48
md_rdone:
        SETPIN  0x0, 0x2            ; 49 MDC low
        HOST_TX r0                  ; 50 data high byte
md_tok:
        HOST_RX r1                  ; 51 any byte: publish the low byte
        JC      md_lo               ; 52
        JMP     md_tok              ; 53
md_lo:
        HOST_TX r3                  ; 54
        JMP     md_idle             ; 55
