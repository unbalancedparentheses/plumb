; Plumb EM4100 (EM4102) 125 kHz RFID tag emulator: Manchester load modulation at RF/64,
; clocked by the reader's field.
; inPin[0]  = the reader's 125 kHz field, squared up (coil -> comparator), the tag's clock.
; outPin[0] = modulation: 1 = coil loaded (drive the gate of the load-modulation transistor).
;
; EM4100: 64-bit frame (9 header ones, 10 rows of 4 data bits + even row parity, 4 column
; parity bits, stop bit 0), bit = 64 field periods (RF/64: 512 us at 125 kHz), Manchester:
; a 1 is loaded in the first half and unloaded in the second, a 0 the other way round.
; Each half bit is exactly 32 rising edges of the field (timing follows the reader's clock, as
; on a real tag); every transition comes 3 to 8 cycles (60-160 ns) after a field rising edge.
; Host protocol: the 64 frame bits as 8 bytes, MSB first (header, rows and parities built by
; the host). Bytes are taken one per 8 bits: stream them, and keep streaming the frame to
; repeat it as a tag does. When the FIFO is empty at a byte boundary the coil is unloaded.
; Registers: r0 = byte being sent, r1 = bits left in it, r2 = field edges left in the half.

        SETPIN  0x0, 0x1            ;  0 coil unloaded
        SETOE   0x1, 0x1            ;  1
em_idle:
        HOST_RX r0                  ;  2
        JC      em_sync             ;  3
        JMP     em_idle             ;  4
em_sync:
        WAITPIN_RISE 0              ;  5 start on a field rising edge
em_byte:
        LDI     r1, 8               ;  6
em_bit:
        SHL     r0                  ;  7 carry <- bit (MSB first)
        JC      em_one              ;  8
        SETPIN  0x0, 0x1            ;  9 0: first half unloaded
        JMP     em_h1               ; 10
em_one:
        SETPIN  0x1, 0x1            ; 11 1: first half loaded
        NOP     0                   ; 12
em_h1:
        LDI     r2, 32              ; 13
em_w1:
        WAITPIN_RISE 0              ; 14 32 field periods
        DJNZ    r2, em_w1           ; 15
        JC      em_one2             ; 16
        SETPIN  0x1, 0x1            ; 17 0: second half loaded
        JMP     em_h2               ; 18
em_one2:
        SETPIN  0x0, 0x1            ; 19 1: second half unloaded
        NOP     0                   ; 20
em_h2:
        LDI     r2, 32              ; 21
em_w2:
        WAITPIN_RISE 0              ; 22
        DJNZ    r2, em_w2           ; 23
        DJNZ    r1, em_bit          ; 24
        HOST_RX r0                  ; 25 next byte
        JC      em_byte             ; 26
        SETPIN  0x0, 0x1            ; 27 none: stop modulating
        JMP     em_idle             ; 28
