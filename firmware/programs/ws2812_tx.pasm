; Plumb WS2812B ("NeoPixel") Single-Wire Asymmetric Pulse-Width Transmitter
; Proves timing-critical pulse-width modulation impossible on fixed UART/SPI/I2C blocks!
;
; Timing (16 cycles/bit exact — scales directly to 1.25 us at 12.8 MHz or 60 cyc at 48 MHz):
;   Bit 0: T0H = 5 cycles HIGH (31.25%), T0L = 11 cycles LOW (68.75%)
;   Bit 1: T1H = 11 cycles HIGH (68.75%), T1L = 5 cycles LOW (31.25%)
; Transmits 8-bit color channel bytes MSB-first from HOST_RX on outPin[0].

        SETOE   0x1, 0x1            ; drive WS2812B data pin (pin 0)
        SETPIN  0x0, 0x1            ; idle LOW (WS2812B latch/reset state)

ws_wait:
        HOST_RX r0                  ; wait for next 8-bit LED channel byte
        JC      ws_send
        JMP     ws_wait

ws_send:
        LDI     r1, 8               ; 8 bits MSB-first

ws_bit:
        SETPIN  0x1, 0x1            ; (1) rising edge of bit cell
        SHL     r0                  ; (2) carry <- MSB
        JC      ws_one              ; (3)
        ; Bit 0: HIGH cycles 1..5 (5 cyc), LOW cycles 6..16 (11 cyc)
        NOP     1                   ; (4..5) 2 cyc
        SETPIN  0x0, 0x1            ; (6) falling edge -> T0H = 5 cyc exact!
        NOP     8                   ; (7..15) 9 cyc
        DJNZ    r1, ws_bit          ; (16) -> next rising edge at 17 (16 cyc/bit exact!)
        JMP     ws_wait

ws_one:
        ; Bit 1: HIGH cycles 1..11 (11 cyc), LOW cycles 12..16 (5 cyc)
        NOP     7                   ; (4..11) 8 cyc
        SETPIN  0x0, 0x1            ; (12) falling edge -> T1H = 11 cyc exact!
        NOP     2                   ; (13..15) 3 cyc
        DJNZ    r1, ws_bit          ; (16) -> next rising edge at 17 (16 cyc/bit exact!)
        JMP     ws_wait
