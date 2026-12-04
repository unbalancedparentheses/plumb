; Plumb Game Boy link cable, internal-clock side (the clock master), full duplex.
; outPin[0] = SC (serial clock), outPin[1] = SO (serial out); inPin[0] = SI (serial in).
;
; The Game Boy serial port with its internal clock: 8192 Hz (4.194304 MHz / 512), 8 bits MSB
; first, SC idles high, each side shifts its next bit out on the falling edge of SC and samples
; the other's bit on the rising edge (SPI mode 3, no chip select).
; Bit cell: 6,104 cycles = 122.08 us, 8,191.35 Hz (-0.008 % from 8192 Hz). SC falls at cycle 0,
; SO changes at cycle 1, SC rises at cycle 3,052 (low 61.04 us, high 61.04 us) and SI is sampled
; at cycle 3,053. A byte takes 976.6 us, as on the real hardware.
;
; Host protocol: each byte from the host is one transfer; the byte received from the partner
; is published with HOST_TX at the end of the transfer. SC and SO idle high between transfers.
;
; Registers: r0 = byte sent, r1 = bits left, r2 = delay count, r3 = byte received.

        SETPIN  0x3, 0x3            ;  0 SC = 1, SO = 1 (before enabling)
        SETOE   0x3, 0x3            ;  1
gb_idle:
        HOST_RX r0                  ;  2 byte to send
        JC      gb_xfer             ;  3
        JMP     gb_idle             ;  4
gb_xfer:
        LDI     r1, 8               ;  5
        LDI     r3, 0               ;  6
gb_bit:
        SETPIN  0x0, 0x1            ;  7 t0: SC falls
        OUTBIT  r0, 1, 0, 0, 1      ;  8 t1: SO = next bit, MSB first
        LDI     r2, 12              ;  9 t2
gb_lo:
        NOP     249                 ; 10 12 x 251 cycles
        DJNZ    r2, gb_lo           ; 11 t3..3014
        NOP     36                  ; 12 t3015..3051
        SETPIN  0x1, 0x1            ; 13 t3052: SC rises
        INBIT   r3, 0, 0, 0, 1      ; 14 t3053: SI -> r3, MSB first
        LDI     r2, 12              ; 15 t3054
gb_hi:
        NOP     249                 ; 16 12 x 251 cycles
        DJNZ    r2, gb_hi           ; 17 t3055..6066
        NOP     35                  ; 18 t6067..6102
        DJNZ    r1, gb_bit          ; 19 t6103 -> next bit at t6104
        HOST_TX r3                  ; 20 transfer done: the partner's byte
        JMP     gb_idle             ; 21
