; Plumb DMX512-A transmitter (ANSI E1.11), 250 kbit/s at the 50 MHz design clock.
; outPin[0] = data to the DI pin of an RS-485 driver (idle = mark = 1).
;
; Timing, in 20 ns cycles:
;   bit        200 cycles = 4.00 us (E1.11: 4 us +/- 2 %)
;   BREAK      8,800 cycles = 176 us (transmit >= 92 us; 176 us is the common default)
;   MAB        800 cycles = 16 us (transmit >= 12 us)
;   slot       11 bits: start, 8 data LSB first, 2 stop; slots back to back (no MARK between)
; Host protocol: the first byte of a packet (the START code, 0x00 for dimmer data) starts a
; BREAK and MAB; every following byte is the next slot. A packet ends when the FIFO is empty at
; a slot boundary; the line then idles at MARK for at least 1,204.8 us (E1.11's minimum BREAK
; to BREAK time) and until the next byte, which starts a new packet.
; Stream the slots (streaming mode) for packets longer than the 4-byte FIFO.

        SETPIN  0x1, 0x1            ;  0 mark (set before enabling: no low glitch)
        SETOE   0x1, 0x1            ;  1
dmx_idle:
        HOST_RX r0                  ;  2 START code of the next packet
        JC      dmx_break           ;  3
        JMP     dmx_idle            ;  4
dmx_break:
        SETPIN  0x0, 0x1            ;  5 t=0: BREAK
        LDI     r2, 35              ;  6 t=1
dmx_bl:
        NOP     249                 ;  7 35 x 251 cycles
        DJNZ    r2, dmx_bl          ;  8 t=2..8786
        NOP     12                  ;  9 t=8787..8799
        SETPIN  0x1, 0x1            ; 10 t=8800: MAB
        NOP     255                 ; 11
        NOP     255                 ; 12
        NOP     255                 ; 13
        NOP     30                  ; 14 1 + 3 x 256 + 31 = 800 cycles of MAB
dmx_slot:
        SETPIN  0x0, 0x1            ; 15 t=0: start bit
        LDI     r1, 8               ; 16 t=1
        NOP     197                 ; 17 t=2..199
dmx_bit:
        OUTBIT  r0, 0, 0, 0, 0      ; 18 t=200 k: data bit k, LSB first
        NOP     197                 ; 19
        DJNZ    r1, dmx_bit         ; 20 200 cycles per bit
        SETPIN  0x1, 0x1            ; 21 t=1800: two stop bits
        NOP     255                 ; 22 t=1801..2056
        NOP     140                 ; 23 t=2057..2197
        HOST_RX r0                  ; 24 t=2198: next slot?
        JC      dmx_slot            ; 25 t=2199 -> next start bit at 2200
        LDI     r2, 240             ; 26 packet over: MARK for 240 x 251 cycles = 1,204.8 us,
dmx_mbb:                            ;    so BREAK to BREAK is always >= 1,204 us (E1.11)
        NOP     249                 ; 27
        DJNZ    r2, dmx_mbb         ; 28
        JMP     dmx_idle            ; 29 then MARK until the next START code
