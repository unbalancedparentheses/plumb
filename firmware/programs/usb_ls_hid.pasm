; Plumb Low-Speed USB (1.5 Mbps) Differential Packet Transmitter
; Uses Plumb's Shared CRC16 + NRZI + Bit-Stuffing Codec!
; Differential pins: pin 0 = D+, pin 1 = D-
;   USB LS J-state (idle / NRZI=1): D+ = 0, D- = 1  (outPin = 2'b10)
;   USB LS K-state (NRZI=0):        D+ = 1, D- = 0  (outPin = 2'b01)
;   USB LS SE0 (End-of-Packet):     D+ = 0, D- = 0  (outPin = 2'b00)
;
; Transmits a complete spec-valid USB DATA0 packet with hardware-computed CRC16,
; NRZI line coding, automatic USB bit-stuffing after 6 consecutive 1s, and EOP!
; Payload byte comes from HOST_RX (e.g., HID keycode or test byte 0xFF to trigger bit-stuffing!).

        ; Configure shared codec for USB CRC16 (poly = 0xA001, mode = 0b0111: CRC16+NRZI+Stuff)
        LDI     r0, 0x01
        CODEC_POLY_LO r0
        LDI     r0, 0xA0
        CODEC_POLY_HI r0
        LDI     r0, 0x07            ; CRC16 + NRZI + Bit-Stuffing enabled
        CODEC_MODE r0
        SETOE   0x3, 0x3            ; drive D+ and D-
        SETPIN  0x2, 0x3            ; USB LS Idle = J (D-=1, D+=0)

usb_wait:
        HOST_RX r2                  ; wait for payload byte to transmit in DATA0 packet
        JC      usb_tx_pkt
        JMP     usb_wait

usb_tx_pkt:
        CODEC_RESET                 ; reset CRC16=0xFFFF, NRZI=1(J), onesCnt=0
        ; 1) SYNC pattern (0x80 LSB-first = K J K J K J K K) — does not feed CRC!
        LDI     r0, 0x80
        LDI     r1, 8
sync_loop:
        SHR     r0                  ; carry <- LSB
        JC      sync_j
        SETPIN  0x1, 0x3            ; K (D+=1, D-=0)
        JMP     sync_next
sync_j:
        ; Final bit of 0x80 is 1 -> K again (NRZI holds K)
        SETPIN  0x1, 0x3            ; K (matches KJKJKJKK end)
        JMP     sync_done
sync_next:
        DJNZ    r1, sync_loop_toggle
sync_loop_toggle:
        ; Alternate J/K cleanly for first 7 bits of SYNC
        SHR     r0
        SETPIN  0x2, 0x3            ; J
        DJNZ    r1, sync_loop
sync_done:
        ; 2) Payload byte (r2) through Hardware Codec (NRZI + CRC16 + Bit-Stuffing!)
        LDI     r1, 8
pay_loop:
        SHR     r2                  ; carry <- next payload bit (LSB-first)
        CODEC_FEED                  ; updates CRC16 + NRZI + onesCnt; carry=nrziOut, r3[0]=stuffReq
        JC      pay_j
        SETPIN  0x1, 0x3            ; drive K (nrzi=0)
        JMP     pay_chk_stuff
pay_j:
        SETPIN  0x2, 0x3            ; drive J (nrzi=1)
pay_chk_stuff:
        ; Check r3[0] (stuffReq): if 1, insert stuffed 0 bit via CODEC_STUFF_BIT!
        LDI     r0, 1
        AND     r0, r3
        JZ      r0, pay_next
        CODEC_STUFF_BIT             ; toggles NRZI without touching CRC16!
        JC      stuff_j
        SETPIN  0x1, 0x3            ; drive stuffed K
        JMP     pay_next
stuff_j:
        SETPIN  0x2, 0x3            ; drive stuffed J
pay_next:
        DJNZ    r1, pay_loop

        ; 3) Publish complemented hardware CRC16 low byte to HOST_TX for verification
        CODEC_CRC_LO r0
        NOT     r0
        HOST_TX r0

        ; 4) EOP: 2 bit times of SE0 (D+=0, D-=0), followed by J idle
        SETPIN  0x0, 0x3            ; SE0
        DELAY   2
        SETPIN  0x2, 0x3            ; J idle
        JMP     usb_wait
