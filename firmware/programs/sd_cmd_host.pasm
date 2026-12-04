; Plumb SD card host, SD-bus CMD line at 400 kHz (identification mode; SD Physical Layer spec).
; Lane 2: pin 0 = CMD (uio[0], bidirectional, needs the bus's pull-up), pin 1 = CLK (uio[1];
; add a pull-down so CLK stays low while the host pauses the lanes for a readback).
;
; Clock: 125 cycles = 2.5 us (400 kHz, the identification-mode maximum). CLK falls at cycle 0
; and rises at cycle 62: low 1.24 us, high 1.26 us. The host drives CMD 1 cycle after the falling
; edge; host and card sample CMD on the rising edge. A few cells are stretched by up to 4
; cycles (never shortened), and the clock stops low between response bytes (see below).
;
; A transaction: N clocks with CMD released (high), N from the host (>= 74 at power-up,
; >= 8 between commands: N_CC/N_RC), the 48-bit command token driven on CMD, then, if a response
; is expected, CMD is released and the host waits up to 64 clocks (N_CR) for the card's start
; bit and reads 48 response bits, MSB first. Each response byte is published with HOST_TX. After
; bytes 1..5 the clock stops low until the host sends any byte (the SD bus lets the host stop
; the clock); after byte 6 the program returns to idle. If no start bit comes within 64 clocks,
; 0xFF is published (a real first response byte is < 0x80).
;
; Host protocol: a control byte N (idle clocks; bit 0 = 1 if a 48-bit response is expected, so
; N is odd for CMD8 and even for CMD0), then the 6 bytes of the command token: 01 + index, the
; 32-bit argument, CRC7 << 1 | 1 (computed by the host). A late command byte stretches the clock
; high time. Queue the next transaction only after the last response byte. R2 (136-bit)
; responses and the DAT lines are not handled.
;
; Registers: r0 = byte, r1 = bits left in the byte, r2 = clock / byte count, r3 = control byte,
; then the N_CR count.

        SETPIN  0x0, 0x2            ;  0 CLK = 0 (CMD latch untouched: no glitch when jumped to)
        SETOE   0x2, 0x3            ;  1 drive CLK; CMD released (pulled up)
sd_idle:
        HOST_RX r2                  ;  2 control byte: idle clocks, bit 0 = response expected
        JC      sd_ctl              ;  3
        JMP     sd_idle             ;  4
sd_ctl:
        MOV     r3, r2              ;  5
sd_clk:                             ;    idle clock, CMD released
        SETPIN  0x0, 0x2            ;  6 t0: CLK falls
        NOP     60                  ;  7 t1..61
        SETPIN  0x2, 0x2            ;  8 t62: CLK rises
        DJNZ    r2, sd_clkw         ;  9 t63
        LDI     r2, 6               ; 10 t64: 6 command bytes
        JMP     sd_cfetch           ; 11 t65
sd_clkw:
        NOP     59                  ; 12 t64..123
        JMP     sd_clk              ; 13 t124
sd_cfetch:
        HOST_RX r0                  ; 14 t66: next command byte
        JC      sd_cok              ; 15 t67
        JMP     sd_cfetch           ; 16 late: CLK stays high until it comes
sd_cok:
        LDI     r1, 8               ; 17 t68
        NOP     55                  ; 18 t69..124
sd_cbit:
        SETPIN  0x0, 0x2            ; 19 t0: CLK falls
        OUTBIT  r0, 0, 0, 0, 1      ; 20 t1: CMD = next bit, MSB first
        SETOE   0x1, 0x1            ; 21 t2: drive CMD
        NOP     58                  ; 22 t3..61
        SETPIN  0x2, 0x2            ; 23 t62: CLK rises (the card samples)
        DEC     r1                  ; 24 t63
        JNZ     r1, sd_cwait        ; 25 t64
        DJNZ    r2, sd_cfetch       ; 26 t65: next byte
        SHR     r3                  ; 27 t66: token sent; carry = response expected
        JC      sd_resp             ; 28 t67
sd_nores:
        NOP     55                  ; 29 t68..123 (t69..124 after a response)
        JMP     0                   ; 30 t124: CLK falls, CMD released, idle
sd_cwait:
        NOP     58                  ; 31 t65..123
        JMP     sd_cbit             ; 32 t124
sd_resp:
        LDI     r3, 64              ; 33 t68: N_CR limit
sd_wpre:
        NOP     58                  ; 34 t69..127 (t66..124 from sd_nostart)
sd_wait:                            ;    wait for the card's start bit
        SETPIN  0x0, 0x2            ; 35 t0: CLK falls
        SETOE   0x0, 0x1            ; 36 t1: release CMD
        NOP     59                  ; 37 t2..61
        SETPIN  0x2, 0x2            ; 38 t62: CLK rises
        INBIT   r0, 0, 0, 0, 1      ; 39 t63: sample CMD
        JC      sd_nostart          ; 40 t64
        LDI     r1, 7               ; 41 t65: start bit: 7 more bits in this byte
        LDI     r2, 6               ; 42 t66: 6 response bytes
        NOP     56                  ; 43 t67..123
        JMP     sd_rfall            ; 44 t124
sd_nostart:
        DJNZ    r3, sd_wpre         ; 45 t65
        HOST_TX r0                  ; 46 t66: 64 clocks, no start bit: r0 = 0xFF
        JMP     sd_nores            ; 47 t67
sd_rhs:
        NOP     58                  ; 48 t66..124 (t70..128 after a byte)
sd_rfall:
        SETPIN  0x0, 0x2            ; 49 t0: CLK falls
        JNZ     r1, sd_rlow         ; 50 t1: inside a byte: go on
sd_hs:
        HOST_RX r1                  ; 51 byte boundary: clock stopped low until the host
        JC      sd_hsok             ; 52 has read the byte and sends any byte
        JMP     sd_hs               ; 53
sd_hsok:
        LDI     r1, 8               ; 54
sd_rlow:
        NOP     59                  ; 55 t2..61
        SETPIN  0x2, 0x2            ; 56 t62: CLK rises
        INBIT   r0, 0, 0, 0, 1      ; 57 t63: response bit, MSB first
        DEC     r1                  ; 58 t64
        JNZ     r1, sd_rhs          ; 59 t65
        HOST_TX r0                  ; 60 t66: response byte
        DEC     r2                  ; 61 t67
        JZ      r2, sd_nores        ; 62 t68: all 6 bytes
        JMP     sd_rhs              ; 63 t69
