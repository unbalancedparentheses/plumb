; Plumb Modbus RTU frame transmitter (Modbus over Serial Line V1.02), 19,200 baud 8E1.
; outPin[0] = serial data to the DI pin of an RS-485 driver (idle 1).
;
; Bit time: 2,604 cycles = 52.08 us = 19,201.2 baud (+0.006 %). Character: start, 8 data bits
; LSB first, even parity, 1 stop (11 bits, the spec's default mode). The program computes both
; the parity bit and the frame's CRC-16 (polynomial 0xA001 reflected, initial 0xFFFF) with the
; shared codec, and appends the CRC, low byte first.
;
; Host protocol: the first byte (slave address) starts a frame; every following byte is the next
; frame byte. When the FIFO is empty at a character boundary the frame is over: the program
; sends CRC low, CRC high, then keeps the line idle for 100,489 cycles = 2.01 ms >= 3.5
; characters (t3.5 = 2.005 ms) before it takes the next frame. Characters inside a frame are 45
; to 48 cycles (0.02 characters) apart, well under t1.5. Stream frames longer than the FIFO.
;
; CRC trick: the codec's CRC is fed each data byte (CODEC_CRC_RAW, LSB first) before the byte
; goes out. Feeding the CRC's own low byte shifts it right by 8 (the feedback is 0 on every
; step), so after the CRC low byte has gone out the codec's low byte is the CRC high byte, and
; after that the register is 0.
;
; Registers: r0 = character, r1 = bit count / copy, r2 = delay count, r3 = state (0 data,
; 1 sending CRC low, 2 sending CRC high) with the running parity in bit 7.

        SETPIN  0x1, 0x1            ;  0 idle 1 (set before enabling: no low glitch)
        SETOE   0x1, 0x1            ;  1
        LDI     r2, 0x01            ;  2 CRC polynomial 0xA001 (reflected 0x8005)
        CODEC_POLY_LO r2            ;  3
        LDI     r2, 0xA0            ;  4
        CODEC_POLY_HI r2            ;  5
        LDI     r2, 1               ;  6
        CODEC_MODE r2               ;  7 16-bit CRC, no NRZI, no stuffing
mb_idle:
        HOST_RX r0                  ;  8 slave address: a new frame
        JC      mb_frame            ;  9
        JMP     mb_idle             ; 10
mb_frame:
        CODEC_RESET                 ; 11 CRC = 0xFFFF
        LDI     r3, 0               ; 12 state: data
mb_char:                            ;    feed r0 to the CRC and fold its parity into r3[7]
        MOV     r1, r0              ; 13
        LDI     r2, 8               ; 14
mb_pp:
        SHR     r1                  ; 15 carry <- next bit, LSB first
        JC      mb_pp1              ; 16
        CODEC_CRC_RAW               ; 17
        JMP     mb_pp2              ; 18
mb_pp1:
        CODEC_CRC_RAW               ; 19
        ADDI    r3, 0x80            ; 20 a 1: flip the parity
mb_pp2:
        DJNZ    r2, mb_pp           ; 21
        SETPIN  0x0, 0x1            ; 22 t=0: start bit
        LDI     r1, 9               ; 23 t=1: start + 8 data bit times
        JMP     mb_w                ; 24 t=2
mb_bit:
        OUTBIT  r0, 0, 0, 0, 0      ; 25 t=0: data bit, LSB first
        NOP     1                   ; 26 t=1..2
mb_w:
        LDI     r2, 10              ; 27 t=3
mb_wl:
        NOP     254                 ; 28 10 x 256 cycles
        DJNZ    r2, mb_wl           ; 29 t=4..2563
        NOP     38                  ; 30 t=2564..2602
        DJNZ    r1, mb_bit          ; 31 t=2603 -> next bit at 2604
        OUTBIT  r3, 0, 0, 0, 1      ; 32 t=0: parity bit (r3[7], even), r3 <<= 1
        SHR     r3                  ; 33 t=1: state back, parity cleared
        LDI     r2, 10              ; 34 t=2
mb_pl:
        NOP     254                 ; 35
        DJNZ    r2, mb_pl           ; 36 t=3..2562
        NOP     40                  ; 37 t=2563..2603
        SETPIN  0x1, 0x1            ; 38 t=0: stop bit
        LDI     r2, 10              ; 39 t=1
mb_sl:
        NOP     254                 ; 40
        DJNZ    r2, mb_sl           ; 41 t=2..2561
        NOP     41                  ; 42 t=2562..2603
        JNZ     r3, mb_crc          ; 43 t=2604: stop bit done
        HOST_RX r0                  ; 44 next data byte?
        JC      mb_char             ; 45
        CODEC_CRC_LO r0             ; 46 no: CRC low byte
        LDI     r3, 1               ; 47
        JMP     mb_char             ; 48
mb_crc:
        DEC     r3                  ; 49
        JNZ     r3, mb_end          ; 50 CRC high byte sent
        CODEC_CRC_LO r0             ; 51 CRC low byte sent: the register now holds CRC >> 8
        LDI     r3, 2               ; 52
        JMP     mb_char             ; 53
mb_end:
        LDI     r2, 0               ; 54 inter-frame silence: 1 + 256 x 257
mb_e1:
        NOP     255                 ; 55
        DJNZ    r2, mb_e1           ; 56
        LDI     r2, 135             ; 57 + 1 + 135 x 257 = 100,489 cycles >= t3.5
mb_e2:
        NOP     255                 ; 58
        DJNZ    r2, mb_e2           ; 59
        JMP     mb_idle             ; 60
