; Plumb LIN 2.x master: header and master-to-slave response (LIN Specification 2.2A), 19,200 baud.
; outPin[0] = TXD of a LIN transceiver (idle 1 = recessive).
;
; Bit time Tbit: 2,604 cycles = 52.08 us = 19,201.2 baud (+0.006 %; a master's clock must be
; within +/- 0.5 %). Frame, all bytes 8N1 LSB first:
;   break      13 Tbit dominant (33,852 cycles; spec >= 13 Tbit)
;   delimiter  1 Tbit recessive (spec >= 1 Tbit)
;   sync       0x55, sent by the program
;   PID        protected identifier, from the host
;   data       1..8 bytes from the host
;   checksum   enhanced checksum computed by the program: the inverted 8-bit sum with carry of
;              the PID and the data bytes (LIN 2.x; frames 0x3C/0x3D would need the classic one)
; Bytes inside the frame are 4 to 10 cycles apart (inter-byte space, allowed by the spec).
;
; Host protocol: the PID starts a frame; every following byte is a data byte. When the FIFO is
; empty at a byte boundary the data is over and the checksum goes out. The host computes the
; PID's parity bits.
;
; Registers: r0 = byte, r1 = bit count, r2 = state (0 sync sent, 1 PID or data sent,
; 2 checksum sent), r3 = running checksum.

        SETPIN  0x1, 0x1            ;  0 recessive (set before enabling: no dominant glitch)
        SETOE   0x1, 0x1            ;  1
lin_idle:
        HOST_RX r3                  ;  2 PID: a new frame; the checksum starts with it
        JC      lin_break           ;  3
        JMP     lin_idle            ;  4
lin_break:
        SETPIN  0x0, 0x1            ;  5 t=0: break, 13 Tbit
        LDI     r1, 132             ;  6 t=1
lin_bl:
        NOP     254                 ;  7
        DJNZ    r1, lin_bl          ;  8 t=2..33793
        NOP     57                  ;  9 t=33794..33851
        SETPIN  0x1, 0x1            ; 10 t=0: break delimiter, 1 Tbit
        LDI     r1, 10              ; 11 t=1
lin_dl:
        NOP     254                 ; 12
        DJNZ    r1, lin_dl          ; 13 t=2..2561
        NOP     39                  ; 14 t=2562..2601
        LDI     r0, 0x55            ; 15 t=2602: sync
        LDI     r2, 0               ; 16 t=2603
lin_tx:
        SETPIN  0x0, 0x1            ; 17 t=0: start bit
        LDI     r1, 9               ; 18 t=1: start + 8 data bit times
        JMP     lin_w               ; 19 t=2
lin_bit:
        OUTBIT  r0, 0, 0, 0, 0      ; 20 t=0: data bit, LSB first
        NOP     1                   ; 21 t=1..2
lin_w:
        NOP     255                 ; 22 t=3..
        NOP     255                 ; 23
        NOP     255                 ; 24
        NOP     255                 ; 25
        NOP     255                 ; 26
        NOP     255                 ; 27
        NOP     255                 ; 28
        NOP     255                 ; 29
        NOP     255                 ; 30
        NOP     255                 ; 31 ..t=2562
        NOP     39                  ; 32 t=2563..2602
        DJNZ    r1, lin_bit         ; 33 t=2603 -> next bit at 2604
        SETPIN  0x1, 0x1            ; 34 t=0: stop bit
        LDI     r1, 10              ; 35 t=1
lin_sl:
        NOP     254                 ; 36
        DJNZ    r1, lin_sl          ; 37 t=2..2561
        NOP     41                  ; 38 t=2562..2603
        JZ      r2, lin_pid         ; 39 t=2604: sync sent -> PID
        ADDI    r2, 254             ; 40 state - 2
        JZ      r2, lin_idle        ; 41 checksum sent: frame done
        LDI     r2, 1               ; 42
        HOST_RX r0                  ; 43 next data byte?
        JC      lin_data            ; 44
        MOV     r0, r3              ; 45 no: the checksum
        NOT     r0                  ; 46
        LDI     r2, 2               ; 47
        JMP     lin_tx              ; 48
lin_data:
        ADD     r3, r0              ; 49 sum with carry
        JC      lin_carry           ; 50
        JMP     lin_tx              ; 51
lin_carry:
        INC     r3                  ; 52
        JMP     lin_tx              ; 53
lin_pid:
        MOV     r0, r3              ; 54 the PID
        LDI     r2, 1               ; 55
        JMP     lin_tx              ; 56
