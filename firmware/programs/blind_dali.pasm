; Plumb DALI (IEC 62386-101) control device: sends forward frames, receives backward frames.
; Blind protocol trial; interface in docs/blind-trial/dali/INTERFACE.md.
;
; One bidirectional pad, uio[0] (lane 2 pin 0), the logic-level DALI bus: 1 = idle (bus high),
; 0 = active (bus low). Open drain: outPin[0] = 0 always (reset value), outOe[0] = 1 pulls the
; line low, outOe[0] = 0 releases it to the pull-up. The same pad is read back (inPin[0]).
;
; Timing at 50 MHz: half bit Te = 20,833 cycles (416.66 us), bit 41,666 cycles (1200 bit/s).
; Manchester (bi-phase), MSB first: a 1 is low then high (rising edge mid-bit), a 0 high then
; low. Start bit = 1. Stop condition: the line idle (high) after the last bit.
;
; Host protocol (lane 2 HOST_RX FIFO, 4 deep):
;   1. C = number of frame bytes (2 for a 16-bit forward frame, 3 for 24-bit; 1..8 allowed),
;   2. C bytes, MSB first (address byte first). Push them with C (same configuration session).
; The frame starts as soon as C is read. HOST_TX goes to 0x00 (busy). After the forward frame
; the line is watched 12.5 ms for a backward frame (start edge), which is decoded by
; re-synchronising on every mid-bit edge. Then a 9.2 ms guard, then HOST_TX = status:
;   0x01..0x08  forward frame aborted (a frame byte was missing): bytes not sent; bus released
;   0x09        no backward frame (bus stayed idle for 12.5 ms)
;   0x0A        backward frame received; data byte follows
;   0x0E        bus activity that is not a valid backward frame (framing error, collision)
; Then the lane waits for one more host byte (any value, "fetch") and sets HOST_TX = data byte
; (0x0A: the backward frame's byte; 0x09: 0x00; otherwise undefined). Then it takes the next C.
;
; Registers, TX: r0 = byte being sent, r3 = its complement, r1 = (bit-in-byte * 32) + bytes
; left (ADDI 32 carries out after 8 bits), r2 = delay counter. The start bit is sent as the last
; bit of a pseudo byte (r0 = 0xFF, r3 = 0x00).
; RX: r0 = data, r1 = edges left, r2 = timeout/delay, r3 = window outer counter.
; The codec's NRZI decoder (CODEC_NRZI_DEC) is used as an edge detector: carry = 0 on a change.
; 64 words: the last instruction falls through (pc wraps) to address 0.

        .equ    ST_OK    0x0A
        .equ    ST_FERR  0x0E

wait_n:
        HOST_RX r1                  ;  0 C = frame bytes
        JC      have_n              ;  1
        JMP     wait_n              ;  2
have_n:
        HOST_TX r2                  ;  3 busy (r2 = 0 here)
        ADDI    r1, 225             ;  4 r1 = 7*32 + (C + 1): start bit = last bit of byte 0
        LDI     r0, 0xFF            ;  5 start bit: first half low
        LDI     r3, 0x00            ;  6            second half high

; Bit cell: first-half edge at cycle 0, mid-bit edge at 20,833, next bit at 41,666.
tx_bit:
        OUTBIT  r0, 0, 0, 1, 1      ;  7  0: oe <- bit (bus = NOT bit)
        JZ      r1, rx_start        ;  8  1: all bytes sent: this was the release (stop)
        LDI     r2, 81              ;  9  2
tx_h1:
        NOP     255                 ; 10
        DJNZ    r2, tx_h1           ; 11  3..20819 (81 x 257)
        NOP     12                  ; 12  20820..20832
        OUTBIT  r3, 0, 0, 1, 1      ; 13  20833: oe <- NOT bit (bus = bit)
        ADDI    r1, 32              ; 14  20834: carry after 8 bits
        JC      byte_end            ; 15  20835
        NOP     5                   ; 16  20836..20841
tx_h2:
        LDI     r2, 81              ; 17  20842
tx_h2l:
        NOP     255                 ; 18
        DJNZ    r2, tx_h2l          ; 19  20843..41659
        NOP     4                   ; 20  41660..41664
        JMP     tx_bit              ; 21  41665
byte_end:
        DEC     r1                  ; 22  20836
        JZ      r1, tx_h2           ; 23  20837: last byte done (stop bit 4 cycles early)
        HOST_RX r0                  ; 24  20838: next byte
        MOV     r3, r0              ; 25  20839
        NOT     r3                  ; 26  20840
        JC      tx_h2               ; 27  20841
        SETOE   0x0, 0x1            ; 28  byte missing: release the bus, abort
        JMP     report              ; 29  status = r1 = bytes not sent

; Backward frame window: 37 x 256 x 66 cycles = 12.5 ms from the end of the forward frame.
rx_start:
        LDI     r1, 9               ; 30 edges to decode: start bit mid + 8 data bits
        LDI     r3, 37              ; 31 (r2 = 0 here: 256 inner polls)
rx_win:
        DJNZ    r2, rx_w2           ; 32
        DJNZ    r3, rx_w2           ; 33
        JMP     report              ; 34 no answer: status = r1 = 9, data r0 = 0
rx_w2:
        INBIT   r0, 0, 63, 1, 0     ; 35 peek bus
        JC      rx_win              ; 36 idle high
        LDI     r2, 0               ; 37 start bit (falling edge): 256 polls for its mid edge
rx_sync:
        CODEC_NRZI_DEC              ; 38 rxNrzi <- level now (carry)
rx_ep:
        DJNZ    r2, rx_ep2          ; 39 256 x 131 cycles (1.6 Te) to find the next edge
        JMP     rx_ferr             ; 40
rx_ep2:
        NOP     63                  ; 41
        INBIT   r3, 0, 63, 1, 0     ; 42 peek bus
        CODEC_NRZI_DEC              ; 43 carry = 0 if the level changed
        JC      rx_ep               ; 44
        INBIT   r0, 0, 0, 0, 1      ; 45 mid-bit edge: the new level is the bit
        DEC     r1                  ; 46
        LDI     r2, 121             ; 47 1.5 Te: past any bit-boundary edge
rx_dl:
        NOP     255                 ; 48
        DJNZ    r2, rx_dl           ; 49
        INBIT   r3, 0, 0, 1, 0      ; 50 carry = level in the first half of the next bit
        JNZ     r1, rx_sync         ; 51
        LDI     r1, ST_OK           ; 52 after the last bit: stop condition must be high
        JC      report              ; 53
rx_ferr:
        LDI     r1, ST_FERR         ; 54
report:
        LDI     r3, 7               ; 55 guard: 7 x 256 x 257 cycles = 9.2 ms (r2 = 0)
rep_g:
        NOP     255                 ; 56
        DJNZ    r2, rep_g           ; 57
        DJNZ    r3, rep_g           ; 58
        HOST_TX r1                  ; 59 status
fetch:
        HOST_RX r3                  ; 60 any byte: fetch the data
        JC      got_f               ; 61
        JMP     fetch               ; 62
got_f:
        HOST_TX r0                  ; 63 data; pc wraps to 0
