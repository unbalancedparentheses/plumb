; Plumb Open-Drain I2C Master Byte Transmitter
; Uses true open-drain signaling on bidirectional pins (`uio[0]`=SDA, `uio[1]`=SCL):
;   - outPin[1:0] = 00 always
;   - outOe = 1 pulls line LOW; outOe = 0 releases line HIGH (external pull-up)
; Emits START, 8-bit byte from HOST_RX (MSB-first), reads slave ACK into HOST_TX, STOP.

        SETPIN  0x0, 0x3            ; open-drain outputs always drive 0 when OE=1
        SETOE   0x0, 0x3            ; release SDA=1, SCL=1 (bus idle)
i2c_wait:
        HOST_RX r0                  ; get byte to send
        JC      i2c_go
        JMP     i2c_wait

i2c_go:
        NOT     r0                  ; invert for open-drain OE: bit=0 -> OE=1 (low), bit=1 -> OE=0 (high)
        LDI     r1, 8
        ; START condition: pull SDA low while SCL is high, then pull SCL low
        SETOE   0x1, 0x1            ; SDA = 0 (OE=1)
        DELAY   2
        SETOE   0x2, 0x2            ; SCL = 0 (OE=1)
        DELAY   2
i2c_bit:
        OUTBIT  r0, 0, 1, 1, 1      ; shift inverted MSB -> outOe[0] (SDA), dly=1
        SETOE   0x0, 0x2            ; release SCL = 1 (OE=0)
        DELAY   3                   ; clock high period
        SETOE   0x2, 0x2            ; pull SCL = 0 (OE=1)
        DJNZ    r1, i2c_bit
        ; ACK clock cycle: release SDA, raise SCL, sample SDA (0 = ACK, 1 = NACK)
        SETOE   0x0, 0x1            ; release SDA
        DELAY   1
        SETOE   0x0, 0x2            ; release SCL = 1
        DELAY   1
        LDI     r2, 0
        INBIT   r2, 0, 0, 0, 1      ; sample SDA ACK bit -> r2[0]
        SETOE   0x2, 0x2            ; pull SCL = 0
        ; STOP condition: pull SDA low, release SCL high, then release SDA high
        SETOE   0x1, 0x1            ; SDA = 0
        DELAY   1
        SETOE   0x0, 0x2            ; SCL = 1
        DELAY   2
        SETOE   0x0, 0x1            ; SDA = 1 (STOP!)
        HOST_TX r2                  ; publish ACK status (0=ACK, 1=NACK)
        JMP     i2c_wait
