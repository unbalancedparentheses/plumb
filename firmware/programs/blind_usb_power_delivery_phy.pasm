; Blind trial: USB Power Delivery source, BMC PHY lane (lane 2). See blind_usb_power_delivery.pasm.
; CC = uio[0] (lane 2 pin 0), push-pull while transmitting, Hi-Z otherwise.
; 166 cycles per bit (301.2 kbit/s at 50 MHz), every bit starts with an edge, a 1 has a second
; edge 83 cycles later. Before the first bit the line is driven low for 28 cycles. After the
; last bit, a trailing edge on the bit grid; if it leaves CC high, CC stays high 1 UI and then
; goes low; CC is released 104 cycles after a falling trailing edge, or 102 after that fall.
; HOST_TX (lane 2) = number of frames sent (mod 256), written when CC is released.
;
; Registers: r0 = 1 (toggle mask), r1 = frame count, r2 = {oe, pin} image for WRITE_PINS,
; r3 = answer from the event bus.

        SETPIN  0x0, 0xF            ;  0
        SETOE   0x0, 0xF            ;  1 Hi-Z
        LDI     r0, 1               ;  2
        LDI     r1, 0               ;  3
p_idle: WAITEVT 0, 8                ;  4 start (lane 3)
        LDI     r2, 0x10            ;  5
        WRITE_PINS r2               ;  6 drive CC low
        NOP     20                  ;  7
; One bit per 166 cycles; cycle numbers relative to the request.
p_bit:  EVTOUT  4                   ;  8   0 request next bit
        NOP     1                   ;  9   1..2
        READEVT                     ; 10   3 r3 = 1 (bit 1), 2 (bit 0), 0 (end)
        JZ      r3, p_end           ; 11   4
        XOR     r2, r0              ; 12   5
        WRITE_PINS r2               ; 13   6 bit-start edge
        SHR     r3                  ; 14   7 carry = bit
        JC      p_one               ; 15   8
        NOP     155                 ; 16   9..164
        JMP     p_bit               ; 17 165
p_one:  NOP     78                  ; 18   9..87
        XOR     r2, r0              ; 19  88
        WRITE_PINS r2               ; 20  89 mid-bit edge
        NOP     74                  ; 21  90..164
        JMP     p_bit               ; 22 165
p_end:  XOR     r2, r0              ; 23   5
        WRITE_PINS r2               ; 24   6 trailing edge
        MOV     r3, r2              ; 25   7
        SHR     r3                  ; 26   8 carry = level after the trailing edge
        JC      p_high              ; 27   9
p_low:  NOP     99                  ; 28 hold low
        SETOE   0x0, 0x1            ; 29 release CC
        INC     r1                  ; 30
        HOST_TX r1                  ; 31
        JMP     p_idle              ; 32
p_high: NOP     160                 ; 33  10..170
        LDI     r2, 0x10            ; 34 171
        WRITE_PINS r2               ; 35 172 = trailing edge + 1 UI: CC low
        JMP     p_low               ; 36
