; Plumb HDMI CEC initiator (HDMI 1.4b Supplement 1, CEC), blind protocol trial.
; See docs/blind-trial/cec/INTERFACE.md for the host contract and exact cycle counts.
;
; One bidirectional open-drain pad, uio[0] (lane 2 pin 0): outPin[0] = 0 always,
; outOe[0] = 1 pulls the CEC line low, outOe[0] = 0 releases it to the pull-up.
; 50 MHz: 1 ms = 50,000 cycles.
;
; Host: queue the message bytes (header block first) in lane 2's HOST_RX FIFO. The program
; takes the next byte right after the 8th data bit of each block; if the FIFO is empty then,
; that block is the last one (EOM = 1).
;
; Frame: wait until the line has been high for >= 7 nominal bit periods (16.9 ms), start bit
; (3.65 ms low, 4.55 ms in all), then per block 8 data bits MSB first, EOM, ACK.
; Bit cell (cycles from the falling edge): a 1 is released at 29,953 (0.60 ms), a 0 at 75,013
; (1.50 ms); the line is sampled at 52,482 (1.05 ms); the cell lasts about 119,825 (2.40 ms).
; Every bit the initiator sends as 1 must read back 1 (else arbitration lost / bus error);
; the ACK bit (sent as 1) must read 0 for a directly addressed message and 1 for a broadcast
; (destination 15). The transmission stops after the first bit that fails.
;
; HOST_TX status: 0x00 = sending (written when the header byte is taken),
;   0x04 = done, every block acknowledged;
;   0x01 = a data bit sent as 1 read back 0 (lost arbitration in the header, else bus error);
;   0x03 = a block that was not the last was not acknowledged (NACK);
;   0x09 = the last block was not acknowledged (NACK);
;   0x32 = the EOM bit of the last block, sent as 1, read back 0 (0x02: impossible case).
; After a failure the program discards the bytes still queued in the FIFO.
;
; Bit code in r3 (bit 0 = NOT the bit sent, bit 1 = level expected at the sample point,
; bits 7:2 = what comes next): data bit b: 1 + b; EOM 0: 5; EOM 1: 198; start bit: 9;
; ACK: r2 = 8 + 2*broadcast (+24 for the last block).
; Registers: r0 = block byte with a sentinel 1 below its remaining bits, r1 = loop counter
; (always 0 between loops: every wait loop runs 256 times), r2 = ACK code, r3 = bit code.

        SETPIN  0x0, 0x1            ;  0 open drain: outPin[0] = 0 always
        SETOE   0x0, 0x1            ;  1 release the line
idle:
        HOST_RX r0                  ;  2 header block
        JC      have                ;  3
        JMP     idle                ;  4
have:
        HOST_TX r1                  ;  5 status 0x00: sending (r1 = 0 here)
free:
        LDI     r3, 51              ;  6 signal free time: 51 x 256 x 66 cycles of high line
fi:
        INBIT   r2, 0, 63, 1, 0     ;  7 peek the line, 64 cycles
        JC      fhi                 ;  8
        JMP     free                ;  9 line low: start counting again
fhi:
        DJNZ    r1, fi              ; 10
        DJNZ    r3, fi              ; 11
        SETOE   0x1, 0x1            ; 12 start bit: line low
        LDI     r3, 0xF0            ; 13
        OR      r3, r0              ; 14
        INC     r3                  ; 15 carry = 1 if destination == 15 (broadcast)
        LDI     r2, 2               ; 16
        SHLC    r2                  ; 17
        SHL     r2                  ; 18 r2 = 8 + 2*broadcast: ACK code
pre:
        NOP     255                 ; 19
        NOP     162                 ; 20
        DJNZ    r1, pre             ; 21 256 x 420 cycles: start bit low before the bit cell
        LDI     r3, 9               ; 22 start bit: a 0 cell, then the first block

; Bit cell: the falling edge is at cycle 0 (SETOE below), r3 = bit code, r1 = 0.
bit:
        SETOE   0x1, 0x1            ; 23 0: line low
l1:
        NOP     115                 ; 24
        DJNZ    r1, l1              ; 25 256 x 117 cycles
        OUTBIT  r3, 0, 0, 1, 0      ; 26 29,953: release if the bit is 1
l2:
        NOP     86                  ; 27
        DJNZ    r1, l2              ; 28 256 x 88 cycles
        INBIT   r1, 0, 0, 0, 1      ; 29 52,482: r1 = line level
        XOR     r3, r1              ; 30 r3 bit 0 = 1 if the level is not the expected one
        LDI     r1, 0               ; 31
l3:
        NOP     86                  ; 32
        DJNZ    r1, l3              ; 33
        SETOE   0x0, 0x1            ; 34 75,013: release (a 0 bit ends its low here)
l4:
        NOP     173                 ; 35
        DJNZ    r1, l4              ; 36 256 x 175 cycles
        SHR     r3                  ; 37 carry = bit failed
        JC      bad                 ; 38
        SHR     r3                  ; 39 carry = the bit was an EOM
        JC      ackbit              ; 40
        JZ      r3, nextdata        ; 41 data bit
        DEC     r3                  ; 42
        JZ      r3, block           ; 43 start bit or ACK of a block that was not the last
bad:                                ;    ACK of the last block: r3 = 3, status 4
        INC     r3                  ; 44
        HOST_TX r3                  ; 45 status
drain:
        HOST_RX r0                  ; 46 drop what is left of the message
        JC      drain               ; 47
        JMP     idle                ; 48
nextdata:
        SHL     r0                  ; 49 carry = next data bit
        JNZ     r0, dbit            ; 50 r0 = 0: that was the sentinel, the byte is done
        HOST_RX r0                  ; 51 next block byte, if any
        LDI     r3, 5               ; 52 EOM = 0
        JC      bit                 ; 53
        LDI     r3, 198             ; 54 EOM = 1, then the ACK of the last block
        JMP     bit                 ; 55
ackbit:
        ADD     r3, r2              ; 56 r3 = 0 (more blocks) or 24 (last block), + ACK code
        JMP     bit                 ; 57
block:
        SETC    1                   ; 58
        SHLC    r0                  ; 59 carry = MSB, sentinel 1 into bit 0
dbit:
        LDI     r3, 0               ; 60
        SHLC    r3                  ; 61
        INC     r3                  ; 62 r3 = 1 + bit
        JMP     bit                 ; 63
