; Plumb reader for SLE 4442 / 4432 synchronous memory cards: reset and answer-to-reset (ATR),
; command entry, outgoing data. CLK about 48.7 kHz at the 50 MHz design clock.
; Lane 2 on the bidirectional pads: pin 0 = RST, pin 1 = CLK (outputs), pin 2 = I/O (needs a
; pull-up; the reader drives it push-pull only between START and STOP, when the card listens,
; and releases it otherwise).
;
; Timing, in 20 ns cycles (the card runs at up to 50 kHz):
;   read clock (ATR, outgoing data): 1,027 cycles = 20.54 us per bit (48.7 kHz), CLK high
;     513 (10.26 us), low 514 (10.28 us); I/O is read 5 cycles (100 ns) before CLK rises.
;   command bits: 1,028 cycles per bit (1,031 at byte boundaries), CLK high 513, low >= 515;
;     I/O changes 257 cycles (5.14 us) after CLK falls and 257 cycles before it rises.
;   START: I/O falls 257 cycles (5.14 us) after CLK rises, CLK falls 258 cycles after that;
;   STOP: I/O goes low 3 cycles after the last CLK fall, CLK rises 513 cycles (10.26 us) later,
;     I/O rises 257 cycles (5.14 us) after that and CLK falls 257 cycles later (the 25th clock).
;   reset: RST high, 5.2 us later CLK high for 10.28 us, 5.16 us later RST low; the first ATR
;     bit is read about 10.4 us after RST falls.
;
; Host protocol (HOST_RX):
;   0x01            reset, then read 32 bits (the ATR); publishes byte 0
;   0x02, c, a, d   command entry: START, control c, address a, data d (LSB first), STOP;
;                   queue the four bytes together
;   0x03            outgoing data: read 32 bits (4 bytes); publishes byte 0
;   0x00            HOST_TX the next byte of the last 32-bit read (bytes 1, 2, 3)
;
; A 32-bit read rotates I/O through r3 -> r2 -> r1 -> r0 (through carry). The chain starts as
; 0x7F FF FF FF: the 0 at the top of r3 is a sentinel that reaches the carry after exactly 32
; bits, ending the loop; byte 0 (first on the wire, LSB first) ends up in r0.

        SETPIN  0x0, 0x7            ;  0 RST low, CLK low, I/O latch 0
        SETOE   0x3, 0x7            ;  1 drive RST and CLK; I/O released
sl_pub:
        HOST_TX r0                  ;  2 publish byte k and move the next one down
        MOV     r0, r1              ;  3
        MOV     r1, r2              ;  4
        MOV     r2, r3              ;  5
sl_idle:
        HOST_RX r3                  ;  6 (r3 is free once byte 3 moved to r2)
        JC      sl_cmd              ;  7
        JMP     sl_idle             ;  8
sl_cmd:
        SHR     r3                  ;  9 carry = bit 0
        JC      sl_rd               ; 10 0x01 or 0x03
        JZ      r3, sl_pub          ; 11 0x00
        SETPIN  0x2, 0x2            ; 12 0x02: CLK high
        NOP     255                 ; 13
        SETOE   0x4, 0x4            ; 14 START: I/O driven low while CLK is high
        LDI     r2, 3               ; 15 three bytes
        NOP     255                 ; 16
        SETPIN  0x0, 0x2            ; 17 CLK low
sl_sbyte:
        HOST_RX r0                  ; 18 c, a, d (queued with the command)
        LDI     r1, 8               ; 19
sl_sbit:
        NOP     255                 ; 20 t0..t255 (CLK low)
        OUTBIT  r0, 2, 0, 0, 0      ; 21 t256: I/O = next bit, LSB first
        NOP     255                 ; 22 t257..t512
        SETPIN  0x2, 0x2            ; 23 t513: CLK rises, the card samples
        NOP     255                 ; 24
        NOP     255                 ; 25
        SETPIN  0x0, 0x2            ; 26 t1026: CLK falls
        DJNZ    r1, sl_sbit         ; 27 t1027
        DJNZ    r2, sl_sbyte        ; 28
        SETPIN  0x0, 0x4            ; 29 STOP: I/O low while CLK is low
        NOP     255                 ; 30
        NOP     255                 ; 31
sl_pulse:
        SETPIN  0x2, 0x2            ; 32 CLK high (the STOP pulse, or the reset pulse)
        NOP     255                 ; 33
        SETOE   0x0, 0x4            ; 34 release I/O: it rises while CLK is high (STOP)
        NOP     255                 ; 35
        SETPIN  0x0, 0x2            ; 36 CLK low (after a READ command: the card puts out bit 0)
        JNZ     r3, sl_idle         ; 37 r3 = 1 after a command, 0 during a reset
        NOP     255                 ; 38
        SETPIN  0x0, 0x1            ; 39 RST low: the card puts out ATR bit 0
        JMP     sl_r32              ; 40
sl_rd:
        JNZ     r3, sl_r32          ; 41 0x03 (r3 = 1 after the shift)
        SETPIN  0x1, 0x1            ; 42 0x01: RST high
        NOP     255                 ; 43
        JMP     sl_pulse            ; 44
sl_r32:
        LDI     r3, 0x7F            ; 45 sentinel 0 at the top
        LDI     r2, 0xFF            ; 46
        LDI     r1, 0xFF            ; 47
        LDI     r0, 0xFF            ; 48
        NOP     255                 ; 49
        NOP     255                 ; 50
sl_rbit:
        INBIT   r3, 2, 0, 1, 0      ; 51 t0: carry = I/O (peek)
        SHRC    r3                  ; 52 t1
        SHRC    r2                  ; 53 t2
        SHRC    r1                  ; 54 t3
        SHRC    r0                  ; 55 t4: carry = 0 once the sentinel drops out
        SETPIN  0x2, 0x2            ; 56 t5: CLK rises
        NOP     255                 ; 57 t6..t261
        NOP     255                 ; 58 t262..t517
        SETPIN  0x0, 0x2            ; 59 t518: CLK falls, the card puts out the next bit
        NOP     255                 ; 60 t519..t774
        NOP     250                 ; 61 t775..t1025
        JC      sl_rbit             ; 62 t1026 -> next bit at t1027
        JMP     sl_pub              ; 63 32 bits: publish byte 0
