; Plumb Futaba S.BUS transmitter (receiver side: what an RC receiver sends to a flight
; controller or servo), 100,000 baud 8E2, inverted logic.
; outPin[0] = S.BUS signal (idle low; a UART 1 is low on the wire).
;
; Bit time: 500 cycles = 10.00 us exactly (100 kbaud). Character: start bit (high), 8 data bits
; LSB first, even parity, 2 stop bits (low), all inverted relative to a plain UART. The program
; computes the parity. A frame is 25 bytes: 0x0F, 22 bytes holding sixteen 11-bit channels,
; a flags byte, 0x00; the host packs the channels, sends the 25 bytes and paces frames (every
; 14 ms, or 7 ms in high-speed mode). Between characters the line stays low 37 cycles more than
; the two stop bits (0.07 bit times).
;
; Registers: r0 = character (inverted), r1 = bit count / copy, r2 = count, r3[7] = parity.

        SETPIN  0x0, 0x1            ;  0 idle low (set before enabling)
        SETOE   0x1, 0x1            ;  1
sb_idle:
        HOST_RX r0                  ;  2
        JC      sb_char             ;  3
        JMP     sb_idle             ;  4
sb_char:
        NOT     r0                  ;  5 the wire is inverted
        LDI     r3, 0x80            ;  6 parity of the inverted bits, starting inverted
        MOV     r1, r0              ;  7
        LDI     r2, 8               ;  8
sb_pp:
        SHR     r1                  ;  9
        JC      sb_pp1              ; 10
        JMP     sb_pp2              ; 11
sb_pp1:
        ADDI    r3, 0x80            ; 12
sb_pp2:
        DJNZ    r2, sb_pp           ; 13
        SETPIN  0x1, 0x1            ; 14 t=0: start bit (high)
        LDI     r1, 9               ; 15 t=1: start + 8 data bit times
        JMP     sb_w                ; 16 t=2
sb_bit:
        OUTBIT  r0, 0, 0, 0, 0      ; 17 t=0: inverted data bit, LSB first
        NOP     1                   ; 18 t=1..2
sb_w:
        NOP     255                 ; 19 t=3..258
        NOP     239                 ; 20 t=259..498
        DJNZ    r1, sb_bit          ; 21 t=499 -> next bit at 500
        OUTBIT  r3, 0, 0, 0, 1      ; 22 t=0: inverted even parity bit (r3[7])
        NOP     255                 ; 23 t=1..256
        NOP     242                 ; 24 t=257..499
        SETPIN  0x0, 0x1            ; 25 t=500 -> 0: two stop bits (low)
        NOP     255                 ; 26 t=1..256
        NOP     255                 ; 27 t=257..512
        NOP     255                 ; 28 t=513..768
        NOP     229                 ; 29 t=769..998
        HOST_RX r0                  ; 30 t=999 -> stop bits end at 1000
        JC      sb_char             ; 31
        JMP     sb_idle             ; 32
