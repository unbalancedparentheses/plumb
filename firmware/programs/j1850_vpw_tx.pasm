; Plumb SAE J1850 VPW transmitter (10.4 kbit/s, 1x), 50 MHz.
; outPin[0] = TX to a J1850 VPW transceiver: 1 = active (bus high), 0 = passive (bus low).
;
; Symbols, in 20 ns cycles (SAE J1850 VPW nominal times):
;   SOF          active 10,000 cycles = 200 us
;   short        3,200 cycles = 64 us       long  6,400 cycles = 128 us
;   data         MSB first; symbols alternate passive/active, the first after SOF passive:
;                a passive 1 or active 0 is long, a passive 0 or active 1 is short
;   EOD/EOF/IFS  passive after the last bit, then at least 20,080 cycles = 401.6 us passive
;                before the next SOF (EOF 280 us, IFS >= 300 us)
; Host protocol: bytes of a frame (header, data and the CRC byte, which the host computes); the
; first byte starts a frame, a frame ends when the FIFO is empty at a byte boundary. Stream
; frames longer than 4 bytes. Not done: arbitration (the bus is not read back), IFR, 4x mode.
; Registers: r0 = byte, r1 = bits left in the byte, r2 = delay / scratch, r3 = symbol levels.
; A byte is 8 symbols, an even number, so every byte starts passive: r3 = 0xAA is the level
; pattern, shifted out LSB first with OUTBIT, which also leaves the level in carry.

        SETPIN  0x0, 0x1            ;  0 passive (before enabling: no glitch)
        SETOE   0x1, 0x1            ;  1
vpw_idle:
        HOST_RX r0                  ;  2 first byte of a frame
        JC      vpw_sof             ;  3
        JMP     vpw_idle            ;  4
vpw_sof:
        SETPIN  0x1, 0x1            ;  5 s=0: SOF, active
        LDI     r2, 39              ;  6 s=1
vpw_sl:
        NOP     249                 ;  7 39 x 251: s=2..9790
        DJNZ    r2, vpw_sl          ;  8
        NOP     205                 ;  9 s=9791..9996
        LDI     r3, 0xAA            ; 10 s=9997
        LDI     r1, 8               ; 11 s=9998
        JMP     vpw_bit             ; 12 s=9999 -> first symbol at 10,000
vpw_long:
        LDI     r2, 25              ; 13 t=6
vpw_ll:
        NOP     249                 ; 14 25 x 251: t=7..6281
        DJNZ    r2, vpw_ll          ; 15
        NOP     110                 ; 16 t=6282..6392
        JMP     vpw_tail            ; 17 t=6393 -> tail at 6,394 (T = 6,400)
vpw_bit:
        OUTBIT  r3, 0, 0, 0, 0      ; 18 t=0: next symbol's level, carry <- level
        LDI     r2, 0               ; 19 t=1
        SHLC    r2                  ; 20 t=2: r2 = level
        SHL     r0                  ; 21 t=3: carry <- data bit
        JC      vpw_one             ; 22 t=4
        JNZ     r2, vpw_long        ; 23 t=5: active 0: long
        JMP     vpw_short           ; 24 t=6
vpw_one:
        JZ      r2, vpw_long        ; 25 t=5: passive 1: long
        JMP     vpw_short           ; 26 t=6
vpw_short:
        LDI     r2, 12              ; 27 t=7
vpw_sw:
        NOP     249                 ; 28 12 x 251: t=8..3019
        DJNZ    r2, vpw_sw          ; 29
        NOP     173                 ; 30 t=3020..3193 -> tail at 3,194 (T = 3,200)
vpw_tail:
        DJNZ    r1, vpw_pad         ; 31 T-6
        HOST_RX r0                  ; 32 T-5: next byte?
        JC      vpw_more            ; 33 T-4
        JMP     vpw_eod             ; 34 T-3
vpw_more:
        LDI     r3, 0xAA            ; 35 T-3
        LDI     r1, 8               ; 36 T-2
        JMP     vpw_bit             ; 37 T-1
vpw_pad:
        NOP     3                   ; 38 T-5..T-2
        JMP     vpw_bit             ; 39 T-1
vpw_eod:
        NOP     1                   ; 40 T-2..T-1
        SETPIN  0x0, 0x1            ; 41 T: passive (EOD, EOF, IFS)
        LDI     r2, 80              ; 42
vpw_ifs:
        NOP     249                 ; 43 80 x 251 = 20,080 cycles
        DJNZ    r2, vpw_ifs         ; 44
        JMP     vpw_idle            ; 45
