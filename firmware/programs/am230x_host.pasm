; Plumb AM2302 / DHT22 (Aosong AM230x) host: one measurement, open drain, 50 MHz.
; uio[0] = SDA (lane 2 pin 0), pulled up; outPin[0] = 0 always, pulled low by enabling the driver.
;
; Host protocol: any HOST_RX byte starts a measurement. The 5 bytes the sensor sends
; (humidity high/low, temperature high/low, checksum), MSB first, are published one by one with
; HOST_TX as each is complete: read each back before the next completes (about 0.8 ms later).
;
; Timing, in 20 ns cycles (AM2302 datasheet):
;   start signal  SDA low 50,201 cycles = 1.004 ms (datasheet: 0.8..20 ms, typ. 1 ms), then
;                 released; the sensor answers 20..40 us later with 80 us low and 80 us high
;   each bit      the sensor pulls low 50 us, then releases for 26..28 us (0) or 70 us (1); the
;                 program samples SDA 2,001 cycles = 40.0 us after the rising edge it saw
; Not done: no checksum check (the host has the bytes) and no timeout: with no sensor the
; program waits for its answer until a soft reset.
; Registers: r0 = byte, r1 = bytes left, r2 = delay loop, r3 = bits left in the byte.

        SETPIN  0x0, 0x1            ;  0 open drain: outPin[0] = 0
        SETOE   0x0, 0x1            ;  1 released
am_idle:
        HOST_RX r0                  ;  2 start a measurement?
        JC      am_start            ;  3
        JMP     am_idle             ;  4
am_start:
        SETOE   0x1, 0x1            ;  5 t=0: start signal, SDA low
        LDI     r2, 200             ;  6 t=1
am_sl:
        NOP     249                 ;  7 200 x 251: t=2..50201
        DJNZ    r2, am_sl           ;  8
        SETOE   0x0, 0x1            ;  9 t=50202: release (low 1.004 ms)
        WAITPIN_FALL 0              ; 10 the sensor's response: 80 us low
        WAITPIN_RISE 0              ; 11 80 us high
        LDI     r1, 5               ; 12 5 bytes
am_byte:
        LDI     r3, 8               ; 13
am_bit:
        WAITPIN_RISE 0              ; 14 t=0: end of the bit's 50 us low
        LDI     r2, 7               ; 15 t=1
am_bw:
        NOP     249                 ; 16 7 x 251: t=2..1758
        DJNZ    r2, am_bw           ; 17
        NOP     241                 ; 18 t=1759..2000
        INBIT   r0, 0, 0, 0, 1      ; 19 t=2001: still high at 40 us = 1, MSB first
        DJNZ    r3, am_bit          ; 20
        HOST_TX r0                  ; 21 byte complete
        DJNZ    r1, am_byte         ; 22
        JMP     am_idle             ; 23
