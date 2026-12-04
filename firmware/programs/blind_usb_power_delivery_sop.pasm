; Blind trial: USB Power Delivery source, Preamble + SOP lane (lane 1).
; See blind_usb_power_delivery.pasm. Answers lane 2's first 84 bit requests of a frame:
; 8 x 0xAA (64 Preamble bits, LSB first: 0,1,0,1,...,1), 3 x Sync-1 (11000), 1 x Sync-2 (10001),
; 5b symbols sent LSB first. Uses no pins.
;
; Registers: r0 = bits, r1 = bits left in symbol, r2 = scratch, r3 = symbols left.

k_idle: WAITEVT 0, 8                ;  0 start (lane 3)
        LDI     r3, 12              ;  1
k_sym:  LDI     r0, 0xAA            ;  2
        LDI     r1, 8               ;  3
        MOV     r2, r3              ;  4
        ADDI    r2, 251             ;  5 carry: r3 >= 5, Preamble
        JC      k_bit               ;  6
        LDI     r0, 0x18            ;  7 Sync-1
        LDI     r1, 5               ;  8
        ADDI    r2, 4               ;  9 r2 = r3 - 1
        JNZ     r2, k_bit           ; 10
        LDI     r0, 0x11            ; 11 Sync-2
k_bit:  SHR     r0                  ; 12
        JC      k_one               ; 13
        WAITEVT 0, 4                ; 14
        EVTOUT  2                   ; 15 bit 0
        JMP     k_j                 ; 16
k_one:  WAITEVT 0, 4                ; 17
        EVTOUT  1                   ; 18 bit 1
k_j:    DJNZ    r1, k_bit           ; 19
        DJNZ    r3, k_sym           ; 20
        JMP     k_idle              ; 21
