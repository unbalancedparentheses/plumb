; Plumb Hardware Manchester Receiver (`manchester_rx.pasm`)
; Synchronizes on SOF rising edge, then samples the second half-bit (exact data polarity `b`
; in IEEE 802.3 Manchester `(~b, b)`) at exact 16-cycle bit intervals, publishing to HOST_TX!
;
; Back-to-back frames: `manchester_tx` starts the next SOF 156 cycles after the previous one.
; Bit 7 is sampled outside the loop with no trailing delay and the receiver goes straight back
; to its head (a steady high after a 1 is not a rising edge), so it is armed again 148 cycles
; after the SOF edge. (Sampling bit 7 inside the loop waited out its 15-cycle delay and then
; `WAITPIN_LO 0, 4`; it re-armed at 168, so every frame sent back to back was lost or read
; misaligned; docs/JITTER.md.)

mrx_idle:
        WAITPIN_RISE 0, 29          ; rising edge at t=1; +30 cyc -> t=31 (center of bit 0 2nd half-bit!)
        LDI     r1, 7               ; (32) bits 0..6 in the loop -> first INBIT at t=33 (center of 29..36)

mrx_loop:
        INBIT   r0, 0, 14, 0, 0     ; sample 2nd half-bit -> MSB of r0, dly=14 (15 cyc)
        DJNZ    r1, mrx_loop        ; +1 cyc = 16 cycles/bit exact!

        INBIT   r0, 0, 0, 0, 0      ; bit 7 at the center of its 2nd half-bit, no trailing delay
        HOST_TX r0                  ; publish decoded Manchester byte to host!
        EVTOUT  2                   ; pulse event channel 1
        JMP     mrx_idle
