; Plumb PJDL v5.0 transmitter (PJON Padded Jittering Data Link), mode 1, 50 MHz.
; Blind-trial program: see docs/blind-trial/pjdl/INTERFACE.md for the full contract.
;
; Wire: one bidirectional pad, uio[0] (lane 2, logical pin 0). PJDL devices drive the bus
; push-pull and release it to an external pull-down: driven = outOe[0] = 1 with outPin[0] the
; level, released = outOe[0] = 0 (the pull-down makes it low). Idle: released.
;
; Mode 1 timing in cycles (20 ns): pad (high) 5500 = 110 us, data bit 2200 = 44 us,
; keep-busy pulse 550 = 11 us.
;
; Host protocol (HOST_RX, lane 2 FIFO, in this order):
;   N        number of frame bytes, 1..255 (0 means 256)
;   b0..bN-1 the frame bytes (PJON header, payload and CRC: the host builds them)
;   T        response listen windows, 0 = no synchronous response expected
; Frame: carrier sense (bus low for 27,285 cycles), 3 sync pads (frame initializer), then
; for every byte a sync pad (high 5500, low 2200) and 8 data bits LSB first (2200 each).
; Then the bus is released. If T > 0 the program keeps the bus busy with 550-cycle high
; pulses and listens after each one for the receiver's response (sync pad, sync pad, byte).
; HOST_TX: the response byte (PJON ACK = 0x06), or 0x00 if none (T = 0 or timeout).
;
; Registers: r0 = byte, r1 = bytes left / sample counter, r2 = delay counter / T,
; r3 = pads before the next byte / bits left.

idle:
        HOST_RX r1                  ;  0 N
        JC      cs_start            ;  1
        JMP     idle                ;  2
cs_start:                           ; carrier sense: 255 samples, 107 cycles apart, all low
        LDI     r0, 255             ;  3
cs_loop:
        NOP     40                  ;  4
        INBIT   r3, 0, 63, 1        ;  5 peek the bus
        JC      cs_start            ;  6 busy: start again
        DJNZ    r0, cs_loop         ;  7
        SETPIN  0, 1                ;  8
        SETOE   1, 1                ;  9 drive the (already low) bus
        LDI     r3, 4               ; 10 frame initializer (3 pads) + the first byte's pad
fetch:
        HOST_RX r0                  ; 11 next frame byte
        JC      pad                 ; 12
        JMP     fetch               ; 13 late byte: wait (stretches the bit on the wire)
pad_again:
        NOP     0                   ; 14 1 cycle, so pad-to-pad is exact
pad:                                ;    sync pad: high 5500, low 2200
        SETPIN  1, 1                ; 15 t = 0: high
        LDI     r2, 21              ; 16
pad_hi:
        NOP     255                 ; 17
        DJNZ    r2, pad_hi          ; 18 21 x 257 = 5397
        NOP     100                 ; 19 -> 5500
        SETPIN  0, 1                ; 20 t = 5500: low
        LDI     r2, 8               ; 21
pad_lo:
        NOP     255                 ; 22
        DJNZ    r2, pad_lo          ; 23 8 x 257 = 2056
        NOP     139                 ; 24 -> 2199
        DJNZ    r3, pad_again       ; 25 next pad at 7700
        LDI     r3, 8               ; 26 or the first data bit at 7700
bits:
        OUTBIT  r0, 0, 63, 0, 0     ; 27 t = 0: bit = r0[0], r0 >>= 1 (LSB first)
        LDI     r2, 8               ; 28 64
bit_w:
        NOP     255                 ; 29
        DJNZ    r2, bit_w           ; 30 65..2120
        NOP     77                  ; 31 2121..2198
        DJNZ    r3, bits            ; 32 2199 -> next bit at 2200
        LDI     r3, 1               ; 33 2200: one pad before the next byte
        DJNZ    r1, fetch           ; 34 2201 (next pad rises at 2204)
        SETOE   0, 1                ; 35 2202: release, end of the frame
        SETPIN  1, 1                ; 36 level for keep-busy pulses (pad is released)
        HOST_RX r2                  ; 37 T
        JZ      r2, report          ; 38 no response expected: r0 = 0
listen:
        NOP     255                 ; 39 bus released, let it fall
        LDI     r1, 112             ; 40
sample:
        INBIT   r0, 0, 22, 1        ; 41 peek; 25 cycles per sample
        JC      high                ; 42
        DJNZ    r2, keep_busy       ; 43 low: no response yet
        JMP     report              ; 44 timeout: r0 = 0
keep_busy:
        SETOE   1, 1                ; 45 t = 0: high pulse
        NOP     255                 ; 46
        NOP     255                 ; 47
        NOP     36                  ; 48
        SETOE   0, 1                ; 49 t = 550: release
        JMP     listen              ; 50
high:
        DJNZ    r1, sample          ; 51 high for 112 samples (2775 cycles): a sync pad
        WAITPIN_FALL 0, 0           ; 52 end of the response's first pad
        WAITPIN_RISE 0, 0           ; 53 second pad
        WAITPIN_FALL 0, 0           ; 54 c = its falling edge
        LDI     r1, 9               ; 55 c+1: sync bit + 8 data bits
        LDI     r2, 4               ; 56 c+2: shorter first wait (half a bit)
rx_w:
        NOP     218                 ; 57
        DJNZ    r2, rx_w            ; 58 220 per turn
        NOP     216                 ; 59
        INBIT   r0, 0, 0, 0, 0      ; 60 c+1100+2200k, shifted in LSB first
        LDI     r2, 9               ; 61
        DJNZ    r1, rx_w            ; 62
report:
        HOST_TX r0                  ; 63 then pc wraps to 0 (idle)
