; Plumb Full-Duplex SPI Master (Mode 0: CPOL=0, CPHA=0)
; Output pins: pin 0 = MOSI, pin 1 = SCLK, pin 2 = CS_n (active low)
; Input pin:   pin 0 = MISO
; Pulls TX byte from HOST_RX, shifts MSB-first, captures MISO into r3 -> HOST_TX.

        SETPIN  0x4, 0x7            ; CS_n=1, SCLK=0, MOSI=0 (set before enabling: CS_n never glitches low)
        SETOE   0x7, 0x7            ; enable MOSI, SCLK, CS_n
spi_wait:
        HOST_RX r0                  ; pull TX byte
        JC      spi_xfer
        JMP     spi_wait

spi_xfer:
        LDI     r1, 8               ; 8 bits
        LDI     r3, 0               ; clear RX shift register
        SETPIN  0x0, 0x4            ; assert CS_n = 0
spi_loop:
        OUTBIT  r0, 0, 0, 0, 1      ; drive MOSI = MSB(r0)
        SETPIN  0x2, 0x2            ; SCLK = 1 (rising edge)
        INBIT   r3, 0, 0, 0, 1      ; sample MISO -> LSB(r3), shift left (MSB-first)
        SETPIN  0x0, 0x2            ; SCLK = 0 (falling edge)
        DJNZ    r1, spi_loop
        SETPIN  0x4, 0x4            ; deassert CS_n = 1
        HOST_TX r3                  ; publish captured MISO byte
        JMP     spi_wait
