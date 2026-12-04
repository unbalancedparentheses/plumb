; Plumb ST7735 TFT controller writer (4-line serial interface: CS, SCL, SDA, D/C), write only.
; Lane 2 on the bidirectional pads (all outputs): pin 0 = CSX (active low), pin 1 = SCL
; (idle low), pin 2 = SDA, pin 3 = D/CX (0 = command, 1 = data).
;
; Timing, in 20 ns cycles: 4 cycles per bit = 80 ns (12.5 MHz; ST7735 serial write cycle
; >= 66 ns): SCL falls at t0, SDA changes at t1, SCL rises at t2 (the controller samples:
; 20 ns of setup, 60 ns of hold), SCL high 40 ns and low 40 ns. Bytes are MSB first. Between
; bytes SCL stays low while the next byte is fetched; the host link (one streamed byte per 64
; cycles) sets the sustained rate, about 0.78 Mbyte/s.
; Host protocol (HOST_RX): a header byte h, then its bytes. h = 0: CSX high (end of the
; transaction). Otherwise CSX goes low, D/CX = bit 7 of h, and the next h & 0x7F bytes
; (1..127) are sent with that D/CX: 0x01 then a command byte; 0x80 | n then n parameter or
; pixel bytes.
;
; Registers: r0 = byte, r1 = bytes left, r2 = scratch, r3 = bits left.

        SETPIN  0x1, 0xF            ;  0 CSX high, SCL low, SDA low, D/CX low
        SETOE   0xF, 0xF            ;  1
lcd_idle:
        HOST_RX r1                  ;  2 header
        JC      lcd_hdr             ;  3
        JMP     lcd_idle            ;  4
lcd_hdr:
        JZ      r1, lcd_end         ;  5
        SETPIN  0x0, 0x1            ;  6 CSX low
        MOV     r2, r1              ;  7
        SHL     r2                  ;  8 carry = D/CX
        JC      lcd_dat             ;  9
        SETPIN  0x0, 0x8            ; 10 command
        JMP     lcd_cnt             ; 11
lcd_dat:
        SETPIN  0x8, 0x8            ; 12 data
lcd_cnt:
        LDI     r2, 0x7F            ; 13
        AND     r1, r2              ; 14 byte count
lcd_byte:
        HOST_RX r0                  ; 15
        JC      lcd_go              ; 16
        JMP     lcd_byte            ; 17
lcd_go:
        LDI     r3, 8               ; 18
lcd_bit:
        SETPIN  0x0, 0x2            ; 19 t0: SCL low
        OUTBIT  r0, 2, 0, 0, 1      ; 20 t1: SDA = next bit, MSB first
        SETPIN  0x2, 0x2            ; 21 t2: SCL rises, the controller samples
        DJNZ    r3, lcd_bit         ; 22 t3
        SETPIN  0x0, 0x2            ; 23 SCL low after the byte
        DJNZ    r1, lcd_byte        ; 24
        JMP     lcd_idle            ; 25
lcd_end:
        SETPIN  0x1, 0x1            ; 26 CSX high
        JMP     lcd_idle            ; 27
