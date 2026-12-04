; Blind trial: infrared remote-control transmitter (IRMP protocols), ENCODER lane.
; Load on LANE 0, together with blind_ir_irmp_mod.pasm on LANE 1. Interface:
; docs/blind-trial/ir_irmp/INTERFACE.md.
;
; This lane does no timing. It turns a frame from the host FIFO into a sequence of "units"
; (one unit = one protocol time quantum: NEC/Samsung 562.6 us, SIRC 600.2 us, RC-5 889.2 us),
; each a mark (IR burst) or a space. Lane 1 plays one unit at a time: at the start of each unit
; it pulses event 0 (request); this lane answers 3 cycles later with event 1 (mark), with
; nothing (space), or with a mode code in events 3:2 (switch the unit length and carrier, play a
; space). An answer always comes exactly 2 cycles after the WAITEVT that sees the request.
;
; Host frame: header byte = proto << 6 | nbits, then ceil(nbits / 8) payload bytes, the frame
; bits in wire order, the first bit in bit 0 of the first payload byte.
;   proto 0 NEC (leader 16 mark + 8 space units; nbits = 0 sends the NEC repeat frame)
;   proto 1 Samsung32 (leader 8 + 8 units)
;   proto 2 Sony SIRC (leader 4 mark units)
;   proto 3 Philips RC-5 (Manchester, no leader)
;
; Unit patterns, read MSB first by unit_loop: 1 = space, 0 = mark, the lowest 1 is a sentinel.
; Pulse-distance and pulse-width bits are written space first, so every protocol's 0 bit is
; "space, mark" (0xA0) and only the 1 bit differs (r2):
;   NEC/Samsung  1 = S S S M (0xE8)    SIRC 1 = S M M (0x90)    RC-5 (bit inverted) S M / M S
; The mark that opens each pulse-distance bit closes the leader, and the last mark is the stop bit.
;
; Registers: r0 payload byte with a 1 sentinel above the unsent bits (0 = load the next byte),
;            r1 bits left << 2, r2 pattern for a 1 bit, r3 header / current pattern.

        .equ M          0x2         ; answer: mark unit
        .equ MODE_NEC   0x4         ; answer: unit = NEC, play a space
        .equ MODE_SIRC  0x8
        .equ MODE_RC5   0xC
        .equ P_ZERO     0xA0        ; S M
        .equ P1_NEC     0xE8        ; S S S M
        .equ P1_SIRC    0x90        ; S M M
        .equ P1_RC5     0x60        ; M S (RC-5 bits are inverted on load, see below)
        .equ LEAD_SIRC  0x08        ; M M M M
        .equ NEC_SP     0xF4        ; S S S S M: second half of the leader space, first mark
        .equ NEC_RPT    0x40        ; M: repeat frame, after 4 spaces (2.25 ms)
        .equ GAP        72          ; space units after every frame

idle:   HOST_RX r3                  ;  0 header
        JC      frame               ;  1
        JMP     idle                ;  2
frame:  SHL     r3                  ;  3 carry = header bit 7
        JC      sr                  ;  4
        SHL     r3                  ;  5 carry = bit 6 (Samsung)
        MOV     r1, r3              ;  6 r1 = nbits << 2 (keeps carry)
        WAITEVT 1                   ;  7
        NOP                         ;  8
        EVTOUT  MODE_NEC            ;  9 one space unit in NEC mode
        LDI     r2, 8               ; 10 Samsung: 8 leader mark units
        JC      lm                  ; 11
        LDI     r2, 16              ; 12 NEC: 16
lm:     WAITEVT 1                   ; 13
        NOP                         ; 14
        EVTOUT  M                   ; 15
        DJNZ    r2, lm              ; 16
        LDI     r3, NEC_SP          ; 17
        JNZ     r1, ls              ; 18
        LDI     r3, NEC_RPT         ; 19 nbits = 0: repeat frame
ls:     LDI     r2, 4               ; 20 four leader space units
lsl:    WAITEVT 1                   ; 21
        DJNZ    r2, lsl             ; 22
        LDI     r2, P1_NEC          ; 23
        JMP     unit_loop           ; 24
sr:     SHL     r3                  ; 25 carry = bit 6 (RC-5)
        MOV     r1, r3              ; 26
        JC      rc5                 ; 27
        WAITEVT 1                   ; 28
        NOP                         ; 29
        EVTOUT  MODE_SIRC           ; 30
        LDI     r2, P1_SIRC         ; 31
        LDI     r3, LEAD_SIRC       ; 32
        JMP     unit_loop           ; 33
rc5:    WAITEVT 1                   ; 34
        NOP                         ; 35
        EVTOUT  MODE_RC5            ; 36
        LDI     r2, P1_RC5          ; 37
next_bit:
        JZ      r1, gap             ; 38 no bits left
        ADDI    r1, 0xFC            ; 39 one bit fewer
        SHR     r0                  ; 40 carry = next bit
        JNZ     r0, have            ; 41 sentinel still there: carry is a payload bit
        HOST_RX r0                  ; 42 next payload byte
        MOV     r3, r2              ; 43 RC-5 (r2 bit 7 clear): invert the byte, so that
        SHL     r3                  ; 44 a 1 picks S M (P_ZERO) and a 0 picks M S (r2)
        JC      ld                  ; 45
        NOT     r0                  ; 46
ld:     SETC    1                   ; 47
        SHRC    r0                  ; 48 carry = bit 0, sentinel into bit 7
have:   MOV     r3, r2              ; 49 a 1 bit
        JC      unit_loop           ; 50
        LDI     r3, P_ZERO          ; 51 a 0 bit
unit_loop:
        SHL     r3                  ; 52 carry = 1: space, 0: mark
        JZ      r3, next_bit        ; 53 only the sentinel was left
        WAITEVT 1                   ; 54 request from lane 1
        JC      unit_loop           ; 55 space: no answer
        EVTOUT  M                   ; 56 mark
        JMP     unit_loop           ; 57
gap:    LDI     r0, GAP             ; 58 inter-frame space; leaves r0 = 0 for the next frame
gp:     WAITEVT 1                   ; 59
        DJNZ    r0, gp              ; 60
        JMP     idle                ; 61
