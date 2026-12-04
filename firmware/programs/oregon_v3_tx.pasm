; Plumb Oregon Scientific v3 weather-sensor transmitter (433.92 MHz OOK), baseband.
; outPin[0] = keying input of an OOK transmitter module (1 = carrier on).
;
; Oregon Scientific protocol v3 (as described in the "Oregon Scientific RF Protocol" notes
; that rtl_433 and sigrok's ook_oregon follow; there is no official specification):
; Manchester at 1024 bit/s, each bit carried in its first half (1 = carrier on then off,
; 0 = off then on), bits sent LSB first within each nibble.
; Bit cell: 48,828 cycles = 976.56 us (1,024.0 bit/s); the level changes at cycle 24,414.
; The host builds the message: 24 preamble 1s, the sync nibble 0xA (0101 on the air), then the
; sensor's data nibbles (ID, channel, rolling code, flags, readings, checksum).
;
; Host protocol: the message as bytes, bits in air order LSB first. The first byte starts the
; message; the next byte is taken at the end of each byte; when the FIFO is empty there the
; message ends and the carrier stays off. Stream long messages (a byte lasts 7.8 ms).
;
; Registers: r0 = byte being sent, r1 = bits left in the byte, r2 = delay count,
; r3 = complement of r0 (its bit 0 is the second half of the current bit).

        SETPIN  0x0, 0x1            ;  0 carrier off (before enabling)
        SETOE   0x1, 0x1            ;  1
or_idle:
        HOST_RX r0                  ;  2 first byte of a message
        JC      or_go               ;  3
        JMP     or_idle             ;  4
or_go:
        LDI     r1, 8               ;  5
        MOV     r3, r0              ;  6
        NOT     r3                  ;  7
or_bit:
        OUTBIT  r0, 0, 0, 0, 0      ;  8 t0: first half = the bit, LSB first
        LDI     r2, 97              ;  9 t1
or_l1:
        NOP     249                 ; 10 97 x 251 cycles
        DJNZ    r2, or_l1           ; 11 t2..24348
        NOP     64                  ; 12 t24349..24413
        OUTBIT  r3, 0, 0, 0, 0      ; 13 t24414: second half = its complement
        LDI     r2, 97              ; 14 t24415
or_l2:
        NOP     249                 ; 15
        DJNZ    r2, or_l2           ; 16 t24416..48762
        MOV     r3, r0              ; 17 t48763: complement of the next bit
        NOT     r3                  ; 18 t48764
        DEC     r1                  ; 19 t48765
        JNZ     r1, or_cont         ; 20 t48766
        HOST_RX r0                  ; 21 t48767: end of byte: next one?
        JC      or_more             ; 22 t48768
        NOP     58                  ; 23 t48769..48827: none: finish the bit,
        SETPIN  0x0, 0x1            ; 24 t48828: carrier off, end of message
        JMP     or_idle             ; 25
or_more:
        LDI     r1, 8               ; 26 t48769
        MOV     r3, r0              ; 27 t48770
        NOT     r3                  ; 28 t48771
        NOP     54                  ; 29 t48772..48826
        JMP     or_bit              ; 30 t48827 -> next bit at t48828
or_cont:
        NOP     59                  ; 31 t48767..48826
        JMP     or_bit              ; 32 t48827
