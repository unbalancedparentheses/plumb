; Blind trial: Intel LPC host, clock lane (lane 3). Companion of blind_lpc.pasm (lane 2).
; See docs/blind-trial/lpc/INTERFACE.md.
;
; Pins (identity output crossbar for lane 3): 0 = LCLK = uio[4], 1 = LFRAME# = uio[5],
; 2 = LRESET# = uio[6] (held high), 3 = uio[7] not driven.
; Inputs 0..3 must be routed to LAD0..LAD3 = uio_in[3:0] (input crossbar 12..15 <- 8..11).
;
; Every LCLK pulse is one chip cycle high (20 ns). LCLK rests low between clocks.
; LAD is sampled with LCLK low, at least 2 cycles after LCLK fell, before the next rise.

        .equ    L 1                 ; extra low time before sampling LAD
        .equ    X 2                 ; extra low time between clocks this lane makes on its own

        SETPIN  0x6, 0x7            ; LCLK low, LFRAME# high, LRESET# high
        SETOE   0x7, 0x7
serve:
        WAITEVT 0, 1                ; clock request from lane 2
        READEVT                     ; r3 = 0 plain, 2 START, 4 read hand-off, 6 write hand-off
        JNZ     r3, special
pulse:
        SETPIN  0x1, 0x1            ; LCLK rises
        SETPIN  0x2, 0x3            ; LCLK falls, LFRAME# high
        JMP     serve
special:
        ADDI    r3, 0xFE            ; START -> 0, read -> 2, write -> 4
        JNZ     r3, sync0
        SETPIN  0x0, 0x2            ; LFRAME# low for the START clock
        JMP     pulse
sync0:
        LDI     r1, 3               ; clocks without a defined SYNC before an abort
sync:
        DELAY   L
        READ_PINS r0                ; r0 = LAD
        SETPIN  0x1, 0x1
        SETPIN  0x0, 0x1            ; the clock that carries this SYNC nibble
        JZ      r0, ready           ; 0000 ready
        MOV     r2, r0
        ADDI    r2, 0xF6
        JZ      r2, ready           ; 1010 error: the cycle still completes
        ADDI    r2, 5
        SHR     r2
        JZ      r2, sync            ; 0101 short wait, 0110 long wait: no limit
        DJNZ    r1, sync            ; anything else counts toward the abort
abort:
        HOST_TX r0                  ; the nibble that caused the abort
        SETPIN  0x0, 0x2            ; LFRAME# low
        LDI     r1, 3
ab:
        SETPIN  0x1, 0x1            ; abort clocks 1..3, LAD released
        SETPIN  0x0, 0x1
        DELAY   X
        DJNZ    r1, ab
        EVTOUT  12
        EVTOUT  12                  ; lane 2 drives LAD = 1111 now
        DELAY   3
        SETPIN  0x1, 0x1            ; abort clock 4
        SETPIN  0x2, 0x3            ; LFRAME# high
        DELAY   X
        JMP     pulse               ; one clock with LFRAME# high, then idle
ready:
        ADDI    r3, 0xFE            ; read -> 0
        JNZ     r3, ptar
        LDI     r1, 2
din:                                ; DATA, least significant nibble first
        DELAY   L
        INBIT   r2, 0
        INBIT   r2, 1
        INBIT   r2, 2
        INBIT   r2, 3
        SETPIN  0x1, 0x1
        SETPIN  0x0, 0x1
        DJNZ    r1, din
        HOST_TX r2                  ; read data
ptar:
        LDI     r1, 2
pt:                                 ; TAR from the peripheral: 2 clocks
        DELAY   X
        SETPIN  0x1, 0x1
        SETPIN  0x0, 0x1
        DJNZ    r1, pt
        JZ      r0, okc
        EVTOUT  10
        EVTOUT  10                  ; error SYNC
        JMP     serve
okc:
        EVTOUT  8
        EVTOUT  8                   ; ready
        JMP     serve
