; Plumb Atmel/Microchip AVR PDI programmer (ATxmega Program and Debug Interface), physical layer.
; Lane 2: pin 0 = PDI_DATA (uio[0], bidirectional), pin 1 = PDI_CLK (uio[1], to the RESET pin).
;
; PDI_CLK: about 1 MHz (PDI allows 0.1..10 MHz). Every bit cell is low 25 cycles (500 ns) then
; high 23 to 30 cycles: cells that do bookkeeping stretch the high phase (the interface is
; synchronous; the device only uses the edges). The programmer changes PDI_DATA on the falling
; edge and the device samples it on the rising edge; when the device sends, it changes PDI_DATA
; on the falling edge and the programmer samples it one cycle after the rising edge.
; Frames are 12 bits: start 0, 8 data LSB first, even parity (computed here), 2 stop bits 1.
; Between frames PDI_DATA idles high and the clock keeps running; after reset these idle cells
; (the host waits >= 16 of them before its first byte) are the PDI enable sequence.
;
; Host protocol: every FIFO byte is sent as one frame. After an LDCS instruction (0x80..0x8F)
; the program releases PDI_DATA, keeps clocking until the device's start bit (the device first
; idles for its guard time), reads the byte, publishes it with HOST_TX, clocks the device's
; parity and stop bits, and drives PDI_DATA again with the next frame. Other reads (LD, LDS)
; are not supported.
;
; Registers: r0 = frame byte, r1 = cells left, r2 = byte sent (for the LDCS check) / read
; flag, r3 = count of 1 bits (bit 0 = even parity), then a phase marker.

        SETPIN  0x3, 0x3            ;  0 PDI_DATA = 1, PDI_CLK = 1 (set before enabling)
        SETOE   0x3, 0x3            ;  1
pdi_idle:                           ;    idle cell, PDI_DATA high (or released after a read)
        SETPIN  0x0, 0x2            ;  2 t=0: falling edge
        NOP     23                  ;  3 t=1..24
        SETPIN  0x2, 0x2            ;  4 t=25: rising edge
        NOP     21                  ;  5 t=26..47
        HOST_RX r0                  ;  6 t=48: next frame byte?
        JC      pdi_tx              ;  7 t=49
        JMP     pdi_idle            ;  8 t=50 -> next cell at 51
pdi_tx:
        MOV     r2, r0              ;  9 keep the byte for the LDCS check
        LDI     r3, 0               ; 10 count of 1 bits
        SETOE   0x3, 0x3            ; 11 drive PDI_DATA (high; it was 1 or released)
        SETPIN  0x0, 0x3            ; 12 t=0: falling edge, start bit 0
        LDI     r1, 8               ; 13 t=1: 8 data cells
        NOP     22                  ; 14 t=2..24
        SETPIN  0x2, 0x2            ; 15 t=25: rising edge
        NOP     23                  ; 16 t=26..49
pdi_bit:                            ;    a cell sending r0[0]
        SETPIN  0x0, 0x2            ; 17 t=0: falling edge
        OUTBIT  r0, 0, 0, 0, 0      ; 18 t=1: PDI_DATA = r0[0], r0 >>= 1, carry = bit
        JC      pdi_one             ; 19 t=2
        JMP     pdi_rise            ; 20 t=3
pdi_one:
        INC     r3                  ; 21 t=3
pdi_rise:
        NOP     20                  ; 22 t=4..24
        SETPIN  0x2, 0x2            ; 23 t=25: rising edge
        NOP     22                  ; 24 t=26..48
        DJNZ    r1, pdi_bit         ; 25 t=49
        MOV     r0, r3              ; 26 after the data: r0[0] = parity
        SHL     r3                  ; 27 r3[7] = 1: the parity cell was sent
        JC      pdi_stop            ; 28
        SHL     r3                  ; 29 r3[6] = 1: the stop cells were sent
        JC      pdi_done            ; 30
        LDI     r3, 0xFE            ; 31 data sent: one parity cell, then marker 0xFE/0xFF
        LDI     r1, 1               ; 32
        JMP     pdi_bit             ; 33 (clock high 8 cycles longer)
pdi_stop:
        LDI     r0, 0xFF            ; 34 two stop cells of 1, then marker 0x40 + 2
        LDI     r3, 0x40            ; 35
        LDI     r1, 2               ; 36
        JMP     pdi_bit             ; 37
pdi_done:
        LDI     r3, 0xF0            ; 38 frame sent: was it LDCS (0x8n)?
        AND     r2, r3              ; 39
        LDI     r3, 0x80            ; 40
        CMPEQ   r2, r3              ; 41
        JC      pdi_rx              ; 42
        JMP     pdi_idle            ; 43
pdi_rx:
        SETOE   0x2, 0x3            ; 44 release PDI_DATA
pdi_rxs:                            ;    clock until the device's start bit
        SETPIN  0x0, 0x2            ; 45 t=0: falling edge
        NOP     24                  ; 46 t=1..25
        SETPIN  0x2, 0x2            ; 47 t=26: rising edge
        INBIT   r0, 0, 21, 1, 0     ; 48 t=27: peek PDI_DATA, t=28..48
        JC      pdi_rxs             ; 49 t=49: still idle (1)
        LDI     r1, 8               ; 50 t=50: start bit seen: 8 data cells
        LDI     r2, 1               ; 51 read flag
pdi_rxb:
        SETPIN  0x0, 0x2            ; 52 t=0: falling edge
        NOP     24                  ; 53 t=1..25
        SETPIN  0x2, 0x2            ; 54 t=26: rising edge
        INBIT   r0, 0, 21, 0, 0     ; 55 t=27: sample, shift in LSB first; t=28..48
        DJNZ    r1, pdi_rxb         ; 56 t=49
        JZ      r2, pdi_idle        ; 57 parity and stop cells clocked: back to idle
        HOST_TX r0                  ; 58 the byte read
        LDI     r2, 0               ; 59
        LDI     r1, 3               ; 60 clock the device's parity and 2 stop bits
        JMP     pdi_rxb             ; 61
