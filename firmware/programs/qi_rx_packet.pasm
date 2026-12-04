; Plumb Qi (WPC) power-receiver packet transmitter: the receiver-to-transmitter communication
; (backscatter / load modulation) at baseband, as the modulation switch control signal.
; outPin[0] = modulation control (drives the receiver's load-modulation switch).
;
; WPC Qi: 2 kbit/s differential bi-phase: the level changes at every bit boundary, and in the
; middle of a bit for a 1. Packet: preamble of 1s (WPC: 11..25; here 12), then each byte as start
; bit 0, 8 data bits LSB first, odd parity, stop bit 1; header, message, checksum (XOR of header
; and message).
; Bit: 25,000 cycles = 500 us (2 kbit/s); mid-bit change 12,500 cycles after the boundary. The
; work between bits takes 5 to 15 cycles depending on the bit, so a bit lasts 24,995 to 25,005
; cycles (500 us +/- 100 ns, +/- 0.02 %); the WPC allows +/- 4 % on the bit rate.
; The parity bit is computed here: the shared codec, with polynomial 0x0001, is a 1-bit
; accumulator: every bit sent is fed with CODEC_CRC_RAW, so crc[0] holds the running parity.
; After CODEC_RESET (crc = 0x001F) and the 12 preamble 1s crc is 1, and each 11-bit byte
; frame (start, data, parity, stop) leaves it at 1 again, so at the parity bit crc[0] is the odd
; parity of the 8 data bits.
;
; Host protocol: the packet bytes: header, message, checksum (computed by the host). The first
; byte starts the packet; the next is taken after each stop bit; when the FIFO is empty there,
; the packet ends with the boundary transition after the last stop bit, and the line keeps
; that level. A byte lasts 5.5 ms.
;
; Registers: r0 = byte being sent, r1 = bits left (11 + 12 preamble at the start), r2 = scratch
; and delay count, r3 = 0x10 | line level (written with WRITE_PINS: pin 0 only).

        SETPIN  0x0, 0x1            ;  0 level 0 (before enabling)
        SETOE   0x1, 0x1            ;  1
        LDI     r3, 0x10            ;  2 r3 = WRITE_PINS image: OE on pin 0, level 0
        CODEC_POLY_HI r1            ;  3 poly[15:8] = 0 (registers are 0 after reset)
        CODEC_MODE r1               ;  4 mode 0: 16-bit CRC engine, no NRZI or stuffing
        LDI     r1, 1               ;  5
        CODEC_POLY_LO r1            ;  6 poly = 0x0001: a parity accumulator
qi_idle:
        HOST_RX r0                  ;  7 header byte starts a packet
        JC      qi_pkt              ;  8
        JMP     qi_idle             ;  9
qi_pkt:
        CODEC_RESET r0              ; 10 crc = 0x001F
        LDI     r1, 23              ; 11 12 preamble bits + 11 bits of the first byte
qi_next:                            ;    choose the next bit into carry
        LDI     r2, 11              ; 12
        CMPLT   r2, r1              ; 13 carry = r1 > 11: preamble
        JC      qi_send             ; 14 preamble bit: 1
        CMPLT   r1, r2              ; 15 carry = r1 < 11
        JC      qi_notstart         ; 16
        JMP     qi_send             ; 17 start bit: carry = 0
qi_notstart:
        LDI     r2, 3               ; 18
        CMPLT   r1, r2              ; 19
        JC      qi_tail             ; 20
        SHR     r0                  ; 21 data bit, LSB first
        JMP     qi_send             ; 22
qi_tail:
        LDI     r2, 2               ; 23
        CMPLT   r1, r2              ; 24 carry = r1 == 1: stop bit, 1
        JC      qi_send             ; 25
        CODEC_CRC_LO r0             ; 26 parity: r0 = crc[7:0] = running parity (r0 is empty now)
        SHR     r0                  ; 27 carry = odd parity of the data bits
qi_send:                            ;    send the bit in carry: t0 = 5..15 cycles after the last
        LDI     r2, 1               ; 28 t0 (LDI, XOR, WRITE_PINS keep carry)
        XOR     r3, r2              ; 29 t1
        WRITE_PINS r3               ; 30 t2: boundary: the level changes
        JC      qi_one              ; 31 t3
        CODEC_CRC_RAW r0            ; 32 t4: feed the 0
        LDI     r2, 99              ; 33 t5
qi_l0:
        NOP     249                 ; 34 99 x 251 cycles
        DJNZ    r2, qi_l0           ; 35 t6..24854
        NOP     133                 ; 36 t24855..24988
        JMP     qi_done             ; 37 t24989
qi_one:
        CODEC_CRC_RAW r0            ; 38 t4: feed the 1
        LDI     r2, 49              ; 39 t5
qi_l1:
        NOP     249                 ; 40 49 x 251 cycles
        DJNZ    r2, qi_l1           ; 41 t6..12304
        NOP     194                 ; 42 t12305..12499
        LDI     r2, 1               ; 43 t12500
        XOR     r3, r2              ; 44 t12501
        WRITE_PINS r3               ; 45 t12502: mid-bit change for a 1
        LDI     r2, 49              ; 46 t12503
qi_l2:
        NOP     249                 ; 47 49 x 251 cycles
        DJNZ    r2, qi_l2           ; 48 t12504..24802
        NOP     186                 ; 49 t24803..24989
qi_done:
        DEC     r1                  ; 50 t24990
        JNZ     r1, qi_next         ; 51 t24991
        HOST_RX r0                  ; 52 t24992: end of a byte frame: next byte?
        JC      qi_nb               ; 53 t24993
        NOP     5                   ; 54 t24994..24999: none: end of packet, but first
        LDI     r2, 1               ; 55 t25000
        XOR     r3, r2              ; 56 t25001
        WRITE_PINS r3               ; 57 t25002: the boundary that ends the stop bit
        JMP     qi_idle             ; 58
qi_nb:
        LDI     r1, 11              ; 59
        JMP     qi_next             ; 60
