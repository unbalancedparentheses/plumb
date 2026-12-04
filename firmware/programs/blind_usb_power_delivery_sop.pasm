; Blind trial: USB Power Delivery source, Preamble + SOP lane (lane 1), and the GoodCRC bit
; slicer. See blind_usb_power_delivery.pasm and docs/blind-trial/usb_power_delivery/INTERFACE.md.
;
; TX: answers lane 2's first 84 bit requests of a frame: 8 x 0xAA (64 Preamble bits, LSB first:
; 0,1,0,1,...,1), 3 x Sync-1 (11000), 1 x Sync-2 (10001), 5b symbols sent LSB first.
;
; RX (only if the host pushed a byte into lane 1's FIFO before the SOP was sent): after the
; frame (the first bit request nobody answers) it slices the far end's BMC on CC. Lane 1's four
; inputs must all be routed to uio_in[0] (crossbar), so READ_PINS reads 0x0 or 0xF. It resyncs on
; every bit-start edge and samples 115..118 cycles after it (a 1 has changed level by then),
; hunts the end of an SOP (last 8 bits 0,1,1,1,0,0,0,1 in time order: the end of
; Sync-1 and all of Sync-2; window 0x8E with the newest bit in bit 7), then sends
; every following bit to lane 0 as a 2-cycle event: 1 = bit 1, 2 = bit 0, 3 = end (no edge for
; 256 cycles after the SOP was found, or no SOP within about 51200 cycles of the first-edge wait;
; edges that stop before an SOP restart that wait).
;
; Registers: TX: r0 = bits, r1 = bits left in symbol, r2 = scratch, r3 = symbols left.
;            RX: r0 = scratch, r1 = SOP hunt window (0 once synced), r2 = CC level image, r3 = timeout.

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
        HOST_RX r0                  ; 21 GoodCRC reception requested?
        JC      k_tx                ; 22
        JMP     k_idle              ; 23
; ---- wait for the end of our frame: a request (4) that nobody answers
k_tx:   WAITEVT 0, 4                ; 24
        NOP     0                   ; 25
        READEVT                     ; 26 answer of lane 3, or 0
        JNZ     r3, k_tx            ; 27
; ---- first edge of the far end's frame, timeout 256 x 200 cycles
        LDI     r1, 0xFF            ; 28 hunting
        READ_PINS r2                ; 29
k_w0:   READ_PINS r0                ; 30
        XOR     r0, r2              ; 31
        JNZ     r0, k_e             ; 32
        NOP     195                 ; 33
        DJNZ    r3, k_w0            ; 34
        JMP     k_end               ; 35
; ---- one bit: edge seen, sample at +115..118
k_e:    XOR     r2, r0              ; 36 level after the edge
        NOP     112                 ; 37
        READ_PINS r0                ; 38
        XOR     r0, r2              ; 39 0x0F if the level changed at mid-bit: a 1
        XOR     r2, r0              ; 40
        ADDI    r0, 255             ; 41 carry = bit
        JZ      r1, k_fwd           ; 42
        SHRC    r1                  ; 43 hunt window, newest bit in bit 7
        MOV     r0, r1              ; 44
        ADDI    r0, 0x72            ; 45 r1 == 0x8E ?
        JNZ     r0, k_wt            ; 46
        LDI     r1, 0               ; 47 synced: forward from the next bit
        JMP     k_wt                ; 48
k_fwd:  JC      k_f1                ; 49
        EVTOUT  2                   ; 50
        EVTOUT  2                   ; 51
        JMP     k_wt                ; 52
k_f1:   EVTOUT  1                   ; 53
        EVTOUT  1                   ; 54
k_wt:   LDI     r3, 64              ; 55
k_w:    READ_PINS r0                ; 56 next edge, timeout 256 cycles
        XOR     r0, r2              ; 57
        JNZ     r0, k_e             ; 58
        DJNZ    r3, k_w             ; 59
        JNZ     r1, k_w0            ; 60 still hunting: stray edges (e.g. our own tail), wait on
k_end:  EVTOUT  3                   ; 61
        EVTOUT  3                   ; 62
        JMP     k_idle              ; 63
