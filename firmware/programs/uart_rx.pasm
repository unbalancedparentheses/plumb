; Plumb UART RX (8N1) Firmware
; Samples pin 0 at 8 cycles/bit, recovers 8-bit byte LSB-first, publishes via HOST_TX.
; Emits event pulse 1 when a byte is received (usable by MitM / bridge lanes!).
;
; Back-to-back frames: bit 7 is sampled outside the loop with no trailing delay, so the
; byte is published 1 cycle after the last sample and the receiver is back at rx_idle by
; cycle 73-74 of the frame (START edge = cycle 0), in the first half of the STOP bit.
; (Sampling bit 7 inside the loop waited out its 7-cycle delay and returned only at
; cycle 80, so a transmitter even 1.3% fast lost the next START edge. Now 7.7-8.5
; clocks/bit receive back-to-back frames.)

rx_idle:
        WAITPIN_FALL 0, 10          ; falling START edge + wait 11 cyc to center of bit 0!
        LDI     r1, 7               ; bits 0..6 in the loop (executed at bit 0 center - 1)
rx_loop:
        INBIT   r0, 0, 6, 0, 0      ; sample pin 0 -> MSB of r0 (shifts right), delay=6 (7 cyc)
        DJNZ    r1, rx_loop         ; 1 cyc -> 8 cycles/bit exact!
        INBIT   r0, 0, 0, 0, 0      ; bit 7 at its center, no trailing delay
        HOST_TX r0                  ; publish decoded byte to host / readback
        EVTOUT  1                   ; notify peer lanes on Event Crossbar channel 0
        WAITPIN_HI 0, 0             ; wait for stop bit high
        JMP     rx_idle
