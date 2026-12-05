; Plumb Microwire host (93C46-style serial EEPROM, also 93C56/66/86), SK = 1 MHz at 50 MHz.
; Lane 2 on the bidirectional pads: pin 0 = CS, pin 1 = SK, pin 2 = DI (to the EEPROM),
; pin 3 = DO (from the EEPROM, input; give it a pull-up).
;
; Bit timing, in 20 ns cycles: SK period 50 cycles = 1.00 us (1 MHz), high 25 cycles (500 ns),
; low 25 cycles (500 ns) inside a chunk; the low phase is longer between chunks (static bus).
; DI changes 2 cycles (40 ns) after SK falls: 460 ns of setup before the next rise and 540 ns
; of hold after the previous one. DO is sampled 48 cycles (960 ns) after SK rises, just before
; the next rise (the EEPROM changes DO after a rise, within tPD).
;
; Host protocol (HOST_RX, one command byte at a time):
;   0x10        CS high (after >= 16 cycles = 320 ns of CS low)
;   n (1..8)    then one data byte: clock its n top bits out on DI, MSB first
;   0x40 | n    clock n bits (1..8) in from DO, MSB first, into r3 (r3 moves to r0 first, so two
;               chunks give a 16-bit word: high byte in r0, low byte in r3)
;   0x00        SK low, CS low; HOST_TX r3 (the last bits read)
;   0x80        HOST_TX r0 (the high byte of a 16-bit read)
;   0x20        status poll after an erase/write: CS high, wait 620 ns (tSV), wait until DO is
;               high (ready), CS low
; The start bit, opcode, address and write data are bits the host sends; a READ is
; out 9 bits (1 10 A5..A0), in 16 bits (93C46 x16); the dummy 0 comes during A0.
;
; Registers: r0 = out shift / high byte, r1 = command / bit count, r2 = scratch, r3 = in shift.

        SETPIN  0x0, 0x7            ;  0 CS, SK, DI low
        SETOE   0x7, 0xF            ;  1 drive CS, SK, DI; DO is an input
mw_idle:
        HOST_RX r1                  ;  2 command
        JC      mw_cmd              ;  3
        JMP     mw_idle             ;  4
mw_cmd:
        MOV     r2, r1              ;  5
        SHL     r2                  ;  6 bit 7
        JC      mw_pub              ;  7
        SHL     r2                  ;  8 bit 6
        JC      mw_rd               ;  9
        SHL     r2                  ; 10 bit 5
        JC      mw_busy             ; 11
        SHL     r2                  ; 12 bit 4
        JC      mw_cs               ; 13
        JZ      r1, mw_end          ; 14
mw_oget:
        HOST_RX r0                  ; 15 out chunk: r1 bits of the next byte
        JC      mw_obit             ; 16
        JMP     mw_oget             ; 17
; Out bit. F = the cycle SK fell (or the chunk start).
mw_obit:
        OUTBIT  r0, 2, 0, 0, 1      ; 18 F+2: DI = next bit, MSB first
        NOP     21                  ; 19 F+3..F+24
        SETPIN  0x2, 0x2            ; 20 F+25 = R: SK rises
        NOP     23                  ; 21 R+1..R+24
        SETPIN  0x0, 0x2            ; 22 R+25: SK falls (new F)
        DJNZ    r1, mw_obit         ; 23 F+1
        JMP     mw_idle             ; 24
; In chunk: r1 = 0x40 | n.
mw_rd:
        LDI     r2, 0x0F            ; 25
        AND     r1, r2              ; 26 n
        MOV     r0, r3              ; 27 keep the previous chunk
        LDI     r3, 0               ; 28
        SETPIN  0x0, 0x4            ; 29 DI low (don't care while reading)
        NOP     9                   ; 30 SK low >= 25 cycles since it fell
mw_ibit:
        SETPIN  0x2, 0x2            ; 31 R: SK rises; the EEPROM shifts out its next bit
        NOP     23                  ; 32 R+1..R+24
        SETPIN  0x0, 0x2            ; 33 R+25: SK falls
        NOP     21                  ; 34 R+26..R+47
        INBIT   r3, 3, 0, 0, 1      ; 35 R+48: sample DO (960 ns after the rise)
        DJNZ    r1, mw_ibit         ; 36 R+49, next rise at R+50
        JMP     mw_idle             ; 37
mw_end:
        SETPIN  0x0, 0x7            ; 38 CS, SK, DI low
        HOST_TX r3                  ; 39
        JMP     mw_idle             ; 40
mw_pub:
        HOST_TX r0                  ; 41
        JMP     mw_idle             ; 42
mw_cs:
        NOP     15                  ; 43 CS low >= 320 ns since the last command
        SETPIN  0x1, 0x1            ; 44 CS high
        JMP     mw_idle             ; 45
mw_busy:
        NOP     15                  ; 46 CS low >= 320 ns (tCSL)
        SETPIN  0x1, 0x1            ; 47 CS high: DO shows ready/busy
        NOP     30                  ; 48 620 ns (tSV)
        WAITPIN_HI 3, 0             ; 49 wait for ready
        SETPIN  0x0, 0x1            ; 50 CS low
        JMP     mw_idle             ; 51
