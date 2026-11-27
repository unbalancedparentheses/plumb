; Plumb Hardware Manchester Receiver (`manchester_rx.pasm`)
; Synchronizes on SOF rising edge, then samples the second half-bit (exact data polarity `b`
; in IEEE 802.3 Manchester `(~b, b)`) at exact 16-cycle bit intervals, publishing to HOST_TX!

mrx_idle:
        WAITPIN_RISE 0, 29          ; rising edge at t=1; +30 cyc -> t=31 (center of bit 0 2nd half-bit!)
        LDI     r1, 8               ; (32) -> first INBIT at t=33 (exact center of 2nd half-bit: 29..36!)

mrx_loop:
        INBIT   r0, 0, 14, 0, 0     ; sample 2nd half-bit -> MSB of r0, dly=14 (15 cyc)
        DJNZ    r1, mrx_loop        ; +1 cyc = 16 cycles/bit exact!

        HOST_TX r0                  ; publish decoded Manchester byte to host!
        EVTOUT  2                   ; pulse event channel 1
        WAITPIN_LO 0, 4             ; wait for idle low
        JMP     mrx_idle
