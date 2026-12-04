; Plumb digital-caliper emulator: the 24-bit clock/data output of cheap generic digital calipers
; (the format sigrok's `caliper` decoder reads), as logic-level signals.
; outPin[0] = CLK, outPin[1] = DATA. Both idle low.
;
; There is no published specification for this interface; the format is the one read by
; sigrok's decoder: 24 bits, LSB first, sampled on the rising edge of CLK. Bits 0..15 are the
; magnitude, bit 20 the sign (1 = negative), bit 23 the unit (0 = 1/100 mm, 1 = 1/2000 inch).
; Bit cell: 650 cycles = 13.00 us (a 76.9 kHz clock): CLK falls at cycle 0, DATA changes at
; cycle 1, CLK rises at cycle 325 (DATA has been stable for 6.48 us), and stays high 325 cycles.
; A frame lasts 24 x 13 us = 312 us; real calipers repeat it every ~100 ms or faster, here the
; host decides when.
;
; Host protocol: one frame = 3 bytes, bits 0..7, 8..15, 16..23 (magnitude low, magnitude high,
; flags). The first byte starts a frame. Queue all three: a later byte stretches the clock high
; time until it arrives.
;
; Registers: r0 = byte being sent, r1 = bits left in the byte, r2 = bytes left in the frame.

        SETPIN  0x0, 0x3            ;  0 CLK = 0, DATA = 0 (before enabling)
        SETOE   0x3, 0x3            ;  1
cal_idle:
        HOST_RX r0                  ;  2 first byte of a frame
        JC      cal_frame           ;  3
        JMP     cal_idle            ;  4
cal_frame:
        LDI     r2, 3               ;  5
        LDI     r1, 8               ;  6
cal_bit:
        SETPIN  0x0, 0x1            ;  7 t0: CLK falls
        OUTBIT  r0, 1, 0, 0, 0      ;  8 t1: DATA = next bit, LSB first
        NOP     255                 ;  9 t2..257
        NOP     66                  ; 10 t258..324
        SETPIN  0x1, 0x1            ; 11 t325: CLK rises (the reader samples DATA)
        DEC     r1                  ; 12 t326
        JNZ     r1, cal_wait        ; 13 t327
        DEC     r2                  ; 14 t328: byte done
        JZ      r2, cal_end         ; 15 t329
cal_fetch:
        HOST_RX r0                  ; 16 t330: next byte
        JC      cal_got             ; 17 t331
        JMP     cal_fetch           ; 18 late byte: CLK stays high until it comes
cal_got:
        LDI     r1, 8               ; 19 t332
        NOP     255                 ; 20 t333..588
        NOP     59                  ; 21 t589..648
        JMP     cal_bit             ; 22 t649 -> next cell at t650
cal_wait:
        NOP     255                 ; 23 t328..583
        NOP     64                  ; 24 t584..648
        JMP     cal_bit             ; 25 t649
cal_end:
        NOP     255                 ; 26 t330..585
        NOP     63                  ; 27 t586..649
        SETPIN  0x0, 0x3            ; 28 t650: CLK falls, DATA = 0: idle
        JMP     cal_idle            ; 29
