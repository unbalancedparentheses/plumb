; Blind trial: USB Power Delivery source, encoder lane (lane 3).
; Interface: docs/blind-trial/usb_power_delivery/INTERFACE.md
;
; Three lanes work together over the event bus:
;   lane 1  blind_usb_power_delivery_sop.pasm  answers the first 84 bit requests:
;           64-bit Preamble (0101...01) and SOP (Sync-1 x3, Sync-2), 4b5b K-codes LSB first.
;   lane 2  blind_usb_power_delivery_phy.pasm  BMC transmitter on uio[0] (CC), 166 cycles/bit.
;   lane 3  this file: host bytes, CRC-32, 4b5b encoding, EOP.
;
; Bit hand-off: lane 2 asks for the next bit with EVTOUT 4 at cycle c; the answering lane is
; already stalled in WAITEVT 4, so it answers EVTOUT 1 (bit 1) or EVTOUT 2 (bit 0) at c+2 and
; lane 2 reads the bus at c+3. No answer (bus 0) ends the frame.
;
; Host (lane 3 FIFO): N = number of message bytes (header + data objects, 2..123), then the
; N bytes in wire order (header low byte first).
;
; Registers: r0 = nibble / 5b symbol, r1 = scratch / bit count, r2 = byte being sent (shifted
; right by 4 per nibble) or CRC byte, r3 = symbols left (2N data + 8 CRC + 1 EOP).

e_idle:  HOST_RX r3                 ;  0 N
         JC      e_go               ;  1
         JMP     e_idle             ;  2
e_go:    CODEC_RESET_32             ;  3 CRC = FFFFFFFF, poly EDB88320 (reflected 04C11DB7)
         EVTOUT  8                  ;  4 start lanes 1 and 2
         ADD     r3, r3             ;  5
         ADDI    r3, 9              ;  6 r3 = 2N + 9 symbols
         LDI     r1, 84             ;  7 lane 1 answers the first 84 requests
e_skip:  WAITEVT 0, 4               ;  8
         DJNZ    r1, e_skip         ;  9
e_next:  MOV     r1, r3             ; 10
         ADDI    r1, 246            ; 11 r1 = r3 - 10, carry: data symbol
         JC      e_data             ; 12
         ADDI    r1, 9              ; 13 r1 = r3 - 1
         JZ      r1, e_eop          ; 14
         CODEC_CRC_LO r2            ; 15 CRC nibble: the next 4 CRC bits are crc[3:0]
         MOV     r0, r2             ; 16
         NOT     r0                 ; 17 the CRC is sent complemented
         JMP     e_mask             ; 18
e_eop:   LDI     r0, 31             ; 19 encodes to 45 = 0b01101 in the low 5 bits: EOP
         JMP     e_enc              ; 20
e_data:  SHR     r1                 ; 21 carry: r3 odd = low nibble = new byte
         JC      e_fetch            ; 22
e_lo:    MOV     r0, r2             ; 23
e_mask:  LDI     r1, 0x0F           ; 24
         AND     r0, r1             ; 25 r0 = nibble
         LDI     r1, 4              ; 26
e_fl:    SHR     r2                 ; 27 feed 4 bits LSB first. For a CRC nibble the bits fed
         CODEC_CRC_RAW              ; 28 are the CRC's own low bits, so it only shifts right.
         DJNZ    r1, e_fl           ; 29
; 4b5b: code = n + (n & 14) + 2 for 4..13, then fix-ups (only the low 5 bits are sent).
e_enc:   MOV     r1, r0             ; 30 r1 = n
         LDI     r0, 14             ; 31
         AND     r0, r1             ; 32
         ADD     r0, r1             ; 33
         ADDI    r0, 2              ; 34 r0 = n + (n & 14) + 2
         ADDI    r1, 242            ; 35 carry: n >= 14
         JC      e_hi               ; 36
         ADDI    r1, 10             ; 37 carry: n >= 4
         JC      e_send             ; 38
         ADDI    r0, 14             ; 39 n = 2, 3: 20, 21
         ADDI    r1, 2              ; 40 carry: n >= 2
         JC      e_send             ; 41
         ADDI    r0, 14             ; 42 n = 0: 30
         ADDI    r1, 1              ; 43 r1 = 0 if n = 1
         JNZ     r1, e_send         ; 44
         ADDI    r0, 10             ; 45 n = 1: 41 = 9 mod 32
         JMP     e_send             ; 46
e_hi:    ADDI    r0, 254            ; 47 n = 14, 15: 28, 29 (and 31 -> 45, EOP)
e_send:  LDI     r1, 5              ; 48
e_bit:   SHR     r0                 ; 49 carry = next symbol bit (LSB first)
         JC      e_b1               ; 50
         WAITEVT 0, 4               ; 51
         EVTOUT  2                  ; 52 bit 0
         JMP     e_bj               ; 53
e_b1:    WAITEVT 0, 4               ; 54
         EVTOUT  1                  ; 55 bit 1
e_bj:    DJNZ    r1, e_bit          ; 56
         DJNZ    r3, e_next         ; 57
         JMP     e_idle             ; 58 next request goes unanswered: end of frame
e_fetch: HOST_RX r2                 ; 59
         JC      e_lo               ; 60
         JMP     e_fetch            ; 61 FIFO empty: wait (stretches the bit; host must keep up)
