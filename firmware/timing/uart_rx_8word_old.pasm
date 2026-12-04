; HISTORICAL FIXTURE (not shipped): the 8-word uart_rx.pasm as it shipped before the
; back-to-back fix. Kept as the timing checker's regression example: it is back at rx_idle only
; 80 cycles after the START edge, so back-to-back frames from a transmitter faster than
; 8 cycles/bit lose the next START edge. `make timing-check` lists its fast-transmitter
; contract as an expected failure; Lean definition `Plumb.Timing.Fixtures.uartRx8`.
;
; Plumb UART RX (8N1) Firmware
; Samples pin 0 at 8 cycles/bit, recovers 8-bit byte LSB-first, publishes via HOST_TX.
; Emits event pulse 1 when a byte is received (usable by MitM / bridge lanes!).

rx_idle:
        WAITPIN_FALL 0, 10          ; falling START edge + wait 11 cyc to center of bit 0!
        LDI     r1, 8               ; 8 data bits (executed at bit 0 center - 1)
rx_loop:
        INBIT   r0, 0, 6, 0, 0      ; sample pin 0 -> MSB of r0 (shifts right), delay=6 (7 cyc)
        DJNZ    r1, rx_loop         ; 1 cyc -> 8 cycles/bit exact!
        HOST_TX r0                  ; publish decoded byte to host / readback
        EVTOUT  1                   ; notify peer lanes on Event Crossbar channel 0
        WAITPIN_HI 0, 0             ; wait for stop bit high
        JMP     rx_idle
