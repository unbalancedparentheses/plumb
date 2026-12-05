; Plumb 3-wire SPI master (half duplex, one bidirectional data line), mode 3, SCK = 5 MHz.
; For sensors with a 3-wire SPI mode (Bosch BMP280/BME280 "spi3w_en", ADXL345 "SPI = 1", ...):
; the first byte is R/W (bit 7, 1 = read) and the register address; then the master writes data
; bytes, or turns the line around and the device returns data bytes.
; Lane 2 on the bidirectional pads: pin 0 = CSB (active low), pin 1 = SCK (idle high, mode 3),
; pin 2 = SDIO (driven by the master, or released for the device to drive).
;
; Bit timing, in 20 ns cycles: 10 cycles = 200 ns per bit (5 MHz). SCK falls at t0, the master
; changes SDIO at t1 (or the device does, after the fall), SCK rises at t5 (the receiver
; samples: 80 ns of setup, 100 ns high, 100 ns low). In a read the master releases SDIO 100 ns
; after the last address bit's rising edge, 60 ns before SCK falls for the first data bit,
; and samples each data bit at t4, 80 ns after the fall.
; Host protocol (HOST_RX):
;   n (1..63), address byte, n data bytes     write: CSB low, address and data out, CSB high
;   0x80 | n (n = 1 or 2), address byte       read n bytes: CSB low, address out, n bytes in,
;                                             CSB high; HOST_TX = the last byte read
;   0x40                                      HOST_TX = the first of two bytes read
;
; Registers: r0 = out byte / first byte read, r1 = byte count, r2 = bit count, r3 = byte in.

        SETPIN  0x3, 0x7            ;  0 CSB high, SCK high, SDIO latch 0
        SETOE   0x3, 0x7            ;  1 drive CSB and SCK; SDIO released
s3_idle:
        HOST_RX r1                  ;  2 header
        JC      s3_hdr              ;  3
        JMP     s3_idle             ;  4
s3_hdr:
        MOV     r2, r1              ;  5
        SHL     r2                  ;  6 carry = read
        JC      s3_rd               ;  7
        SHL     r2                  ;  8 carry = publish
        JC      s3_pub              ;  9
        LDI     r2, 0x3F            ; 10 write
        AND     r1, r2              ; 11 n
        ADDI    r1, 1               ; 12 + the address byte
        SETOE   0x7, 0x7            ; 13 drive SDIO
        SETPIN  0x0, 0x1            ; 14 CSB low
s3_wbyte:
        HOST_RX r0                  ; 15
        JC      s3_wgo              ; 16
        JMP     s3_wbyte            ; 17
s3_wgo:
        LDI     r2, 8               ; 18
s3_wbit:
        SETPIN  0x0, 0x2            ; 19 t0: SCK falls
        OUTBIT  r0, 2, 2, 0, 1      ; 20 t1..t3: SDIO = next bit, MSB first
        NOP     0                   ; 21 t4
        SETPIN  0x2, 0x2            ; 22 t5: SCK rises, the device samples
        NOP     2                   ; 23 t6..t8
        DJNZ    r2, s3_wbit         ; 24 t9
        DJNZ    r1, s3_wbyte        ; 25
        SETPIN  0x1, 0x1            ; 26 CSB high
        SETOE   0x3, 0x7            ; 27 release SDIO
        JMP     s3_idle             ; 28
s3_rd:
        LDI     r2, 0x0F            ; 29
        AND     r1, r2              ; 30 n
        SETOE   0x7, 0x7            ; 31 drive SDIO for the address
        SETPIN  0x0, 0x1            ; 32 CSB low
s3_abyte:
        HOST_RX r0                  ; 33 address byte (bit 7 = 1)
        JC      s3_ago              ; 34
        JMP     s3_abyte            ; 35
s3_ago:
        LDI     r2, 8               ; 36
s3_abit:
        SETPIN  0x0, 0x2            ; 37 t0: SCK falls
        OUTBIT  r0, 2, 2, 0, 1      ; 38 t1..t3
        NOP     0                   ; 39 t4
        SETPIN  0x2, 0x2            ; 40 t5: SCK rises
        NOP     2                   ; 41 t6..t8
        DJNZ    r2, s3_abit         ; 42 t9
        SETOE   0x3, 0x7            ; 43 t10: release SDIO, the device drives it from the next fall
s3_rbyte:
        MOV     r0, r3              ; 44 keep the previous byte
        LDI     r2, 8               ; 45
s3_rbit:
        SETPIN  0x0, 0x2            ; 46 t0: SCK falls, the device puts out its next bit
        NOP     2                   ; 47 t1..t3
        INBIT   r3, 2, 0, 0, 1      ; 48 t4: sample SDIO, MSB first
        SETPIN  0x2, 0x2            ; 49 t5: SCK rises
        NOP     2                   ; 50 t6..t8
        DJNZ    r2, s3_rbit         ; 51 t9
        DJNZ    r1, s3_rbyte        ; 52
        SETPIN  0x1, 0x1            ; 53 CSB high
        HOST_TX r3                  ; 54 the last byte read
        JMP     s3_idle             ; 55
s3_pub:
        HOST_TX r0                  ; 56 the first of two bytes read
        JMP     s3_idle             ; 57
