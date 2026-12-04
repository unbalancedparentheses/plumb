; Plumb FlexRay frame transmitter (communication controller side, TxD/TxEN to a FlexRay bus
; driver), 10 Mbit/s at 50 MHz: 5 cycles per bit. Lane 0: uo0 = TxD, uo1 = TxEN_n (active low),
; ui3 = slot trigger (the action point of the node's slot, from whatever keeps the schedule).
;
; Frame, from the trigger: TSS (TxD low) 15 bits = 75 cycles, FSS (high) 1 bit, then each byte
; as BSS (high, low) + 8 bits MSB first = 50 cycles, then FES (low, high), then TxEN_n high: the
; bus goes idle (channel idle delimiter). TxEN_n is low from the TSS to the end of the FES.
;
; Host protocol (HOST_RX): N = number of frame bytes (5 header + payload + 3 CRC, at most 255),
; then the N bytes, header and frame CRC included (the host computes the header CRC-11 and the
; frame CRC-24). Queue N and the first bytes before the trigger; the rest must arrive one byte
; per 50 cycles: the host link delivers a byte per 64 cycles at best, so with the 4-byte FIFO
; the frame is at most 16 bytes (payload up to 8 bytes). A late byte is not detected.
;
; Registers: r0 = byte being sent, r1 = bytes left.

        SETPIN  0x3, 0x3            ;  0 TxD high (idle), TxEN_n high (off)
        SETOE   0x3, 0x3            ;  1
fr_idle:
        HOST_RX r1                  ;  2 N
        JC      fr_wait             ;  3
        JMP     fr_idle             ;  4
fr_wait:
        WAITPIN_HI 3, 0             ;  5 slot trigger
        SETPIN  0x0, 0x3            ;  6 t0: TxEN_n low, TSS: TxD low
        NOP     73                  ;  7 t1 .. t74
        SETPIN  0x1, 0x1            ;  8 t75: FSS (high)
        NOP     3                   ;  9 t76 .. t79
fr_byte:
        SETPIN  0x1, 0x1            ; 10 c0: BSS, high bit
        HOST_RX r0                  ; 11 c1: next frame byte
        NOP     2                   ; 12 c2 .. c4
        SETPIN  0x0, 0x1            ; 13 c5: BSS, low bit
        NOP     3                   ; 14 c6 .. c9
        OUTBIT  r0, 0, 4, 0, 1      ; 15 c10: bit 7
        OUTBIT  r0, 0, 4, 0, 1      ; 16 c15
        OUTBIT  r0, 0, 4, 0, 1      ; 17 c20
        OUTBIT  r0, 0, 4, 0, 1      ; 18 c25
        OUTBIT  r0, 0, 4, 0, 1      ; 19 c30
        OUTBIT  r0, 0, 4, 0, 1      ; 20 c35
        OUTBIT  r0, 0, 4, 0, 1      ; 21 c40
        OUTBIT  r0, 0, 2, 0, 1      ; 22 c45 .. c47: bit 0
        DEC     r1                  ; 23 c48
        JNZ     r1, fr_byte         ; 24 c49 -> next byte at c50
        SETPIN  0x0, 0x1            ; 25 c50: FES, low bit
        NOP     3                   ; 26
        SETPIN  0x1, 0x1            ; 27 c55: FES, high bit
        NOP     3                   ; 28
        SETPIN  0x2, 0x2            ; 29 c60: TxEN_n high: idle
        JMP     fr_idle             ; 30
