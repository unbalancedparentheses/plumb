; Plumb MIDI 1.0 OUT (MIDI 1.0 Detailed Specification, 1.1 Hardware), 31,250 baud.
; outPin[0] = serial data to a MIDI OUT stage (the UART line drives the current loop through
; the two 220 ohm resistors; idle = 1 = no current).
;
; Bit time: 1,600 cycles = 32.00 us exactly (spec 31.25 kbaud +/- 1 %). 8N1: start bit, 8 data
; bits LSB first, 1 stop bit. Bytes come from the host FIFO and are sent back to back (no idle
; between the stop bit and the next start bit while the FIFO has bytes). The host builds the
; messages (status bytes, running status, SysEx); the program is the wire.

        SETPIN  0x1, 0x1            ;  0 idle 1 (set before enabling: no low glitch)
        SETOE   0x1, 0x1            ;  1
midi_idle:
        HOST_RX r0                  ;  2 next byte
        JC      midi_byte           ;  3
        JMP     midi_idle           ;  4
midi_byte:
        SETPIN  0x0, 0x1            ;  5 t=0: start bit
        LDI     r1, 9               ;  6 t=1: start + 8 data bit times
        JMP     midi_wait           ;  7 t=2
midi_bit:
        OUTBIT  r0, 0, 0, 0, 0      ;  8 t=0: data bit, LSB first
        NOP     1                   ;  9 t=1..2
midi_wait:
        LDI     r2, 6               ; 10 t=3
midi_wl:
        NOP     254                 ; 11 6 x 256 cycles
        DJNZ    r2, midi_wl         ; 12 t=4..1539
        NOP     58                  ; 13 t=1540..1598
        DJNZ    r1, midi_bit        ; 14 t=1599 -> next bit at 1600
        SETPIN  0x1, 0x1            ; 15 t=0: stop bit
        LDI     r2, 6               ; 16 t=1
midi_sl:
        NOP     254                 ; 17
        DJNZ    r2, midi_sl         ; 18 t=2..1537
        NOP     59                  ; 19 t=1538..1597
        HOST_RX r0                  ; 20 t=1598
        JC      midi_byte           ; 21 t=1599 -> next start bit at 1600
        JMP     midi_idle           ; 22 FIFO empty: idle 1
