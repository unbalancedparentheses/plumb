; Plumb WS2812B ("NeoPixel") transmitter, datasheet timing at the 50 MHz design clock.
;
; Bit cell: 62 cycles = 1.24 us (datasheet 1.25 us +/- 600 ns), MSB first on outPin[0].
;   0 bit: high 20 cycles (T0H = 0.40 us), low 42 cycles (T0L = 0.84 us)
;   1 bit: high 40 cycles (T1H = 0.80 us), low 22 cycles (T1L = 0.44 us)
; Every high and low time is within the datasheet's +/- 150 ns.
;
; Bytes come from the host FIFO (three per LED, in G, R, B order). At the end of each byte the
; next one is taken from the FIFO without a gap; the host keeps the FIFO fed (streaming mode)
; for frames longer than four bytes. When the FIFO is empty at a byte boundary the frame is
; over: the line is held low for 15,060 cycles (301 us), longer than the 280 us reset/latch time
; of current WS2812B parts (older parts need 50 us), before the next frame can start.

        SETOE   0x1, 0x1            ;  0 drive the data pin
        SETPIN  0x0, 0x1            ;  1 idle low

ws_wait:
        HOST_RX r0                  ;  2 first byte of a frame
        JC      ws_send             ;  3
        JMP     ws_wait             ;  4

ws_send:
        LDI     r1, 8               ;  5 8 bits per byte

ws_bit:                             ;    cycle 0 of a bit cell
        SETPIN  0x1, 0x1            ;  6 0: rising edge
        SHL     r0                  ;  7 1: carry <- MSB
        JC      ws_one              ;  8 2
        NOP     16                  ;  9 3..19
        SETPIN  0x0, 0x1            ; 10 20: falling edge of a 0 (T0H = 20)
        NOP     18                  ; 11 21..39
        JMP     ws_low              ; 12 40
ws_one:
        NOP     36                  ; 13 3..39
        SETPIN  0x0, 0x1            ; 14 40: falling edge of a 1 (T1H = 40)
ws_low:
        DJNZ    r1, ws_more         ; 15 41
        HOST_RX r0                  ; 16 42: end of byte, next byte?
        JC      ws_next             ; 17 43
        LDI     r2, 60              ; 18 44: no byte: end of frame, latch
ws_rst:
        NOP     249                 ; 19 60 x 251 cycles low
        DJNZ    r2, ws_rst          ; 20
        JMP     ws_wait             ; 21
ws_next:
        LDI     r1, 8               ; 22 44
        NOP     15                  ; 23 45..60
        JMP     ws_bit              ; 24 61 -> next cell at 62
ws_more:
        NOP     18                  ; 25 42..60
        JMP     ws_bit              ; 26 61 -> next cell at 62
