; Plumb Sony SIRC infrared remote transmitter at the 50 MHz design clock.
; outPin[0] = envelope, active low (an IR receiver module's output: low while the 40 kHz
;             carrier is on); outPin[1] = the same envelope active high, to gate a modulator.
; No carrier is generated (see docs/CENSUS.md).
;
; SIRC, unit T = 600 us = 30,000 cycles (all exact):
;   header   mark 4 T = 2.4 ms, space T = 0.6 ms
;   bit      mark 2 T = 1.2 ms (1) or T = 0.6 ms (0), then space T = 0.6 ms; LSB first
; Host protocol: N = number of bits (12, 15 or 20: 7-bit command, then 5- or 8-bit address,
; then for 20 bits an 8-bit extension), then ceil(N/8) bytes holding the bits LSB first.
; Queue N and the first byte before the frame; the FIFO holds up to 4 (enough for 20 bits).
; One frame per request: Sony remotes repeat the frame every 45 ms while a key is held
; (at least 3 times); the host does that.
; Registers: r0 = byte being sent, r1 = bits left, r2 = delay count, r3 = bits left in r0.

        SETPIN  0x1, 0x3            ;  0 idle: envelope off
        SETOE   0x3, 0x3            ;  1
sirc_idle:
        HOST_RX r1                  ;  2 N
        JC      sirc_first          ;  3
        JMP     sirc_idle           ;  4
sirc_first:
        HOST_RX r0                  ;  5 first byte
        JC      sirc_hdr            ;  6
        JMP     sirc_first          ;  7
sirc_hdr:
        SETPIN  0x2, 0x3            ;  8 t=0: header mark
        LDI     r3, 2               ;  9 t=1
sirc_ho:
        LDI     r2, 239             ; 10 2 x (1 + 239 x 251 + 1) = 119,982
sirc_hi:
        NOP     249                 ; 11
        DJNZ    r2, sirc_hi         ; 12
        DJNZ    r3, sirc_ho         ; 13 last at t=119,983
        NOP     15                  ; 14 t=119,984..119,999
        SETPIN  0x1, 0x3            ; 15 t=120,000: header space
        LDI     r2, 119             ; 16 t=120,001
sirc_hs:
        NOP     249                 ; 17 119 x 251 = 29,869: t=120,002..149,870
        DJNZ    r2, sirc_hs         ; 18
        LDI     r3, 8               ; 19 t=149,871
        SHR     r0                  ; 20 t=149,872: carry <- bit 0
        NOP     124                 ; 21 t=149,873..149,997
        JMP     sirc_bit            ; 22 t=149,998 -> first mark at 150,000

; Bit cell: mark at t=0 (a 1 spends 30,000 extra cycles in sirc_one first), space at
; t=30,000, next mark at t=60,000. Carry = the bit at the JC.
sirc_bit:
        JC      sirc_one            ; 23 t=-1
sirc_zero:
        SETPIN  0x2, 0x3            ; 24 t=0: mark
sirc_z1:
        LDI     r2, 119             ; 25 t=1
sirc_m:
        NOP     249                 ; 26 t=2..29,870
        DJNZ    r2, sirc_m          ; 27
        DEC     r1                  ; 28 t=29,871
        DEC     r3                  ; 29 t=29,872
        NOP     126                 ; 30 t=29,873..29,999
        SETPIN  0x1, 0x3            ; 31 t=30,000: space
        LDI     r2, 119             ; 32 t=30,001
sirc_s:
        NOP     249                 ; 33 t=30,002..59,870
        DJNZ    r2, sirc_s          ; 34
        JZ      r1, sirc_idle       ; 35 t=59,871: all bits sent, the line stays at space
        JNZ     r3, sirc_have       ; 36 t=59,872
        HOST_RX r0                  ; 37 t=59,873: next byte
        LDI     r3, 8               ; 38 t=59,874
        JMP     sirc_cont           ; 39 t=59,875
sirc_have:
        NOP     2                   ; 40 t=59,873..59,875
sirc_cont:
        SHR     r0                  ; 41 t=59,876: carry <- next bit
        NOP     120                 ; 42 t=59,877..59,997
        JMP     sirc_bit            ; 43 t=59,998 -> JC at 59,999, mark at 60,000
sirc_one:
        SETPIN  0x2, 0x3            ; 44 t=0: mark
        LDI     r2, 119             ; 45 t=1
sirc_o:
        NOP     249                 ; 46 t=2..29,870
        DJNZ    r2, sirc_o          ; 47
        NOP     128                 ; 48 t=29,871..29,999
        JMP     sirc_z1             ; 49 t=30,000 -> the 0 path from its t=1, 30,000 later
