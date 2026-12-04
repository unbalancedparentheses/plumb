; Blind trial: USB Power Delivery source, GoodCRC checker (lane 0). See
; blind_usb_power_delivery.pasm and docs/blind-trial/usb_power_delivery/INTERFACE.md.
;
; Lane 1 slices the far end's frame and sends the bits after its SOP as events (1 = bit 1,
; 2 = bit 0, 3 = end). This lane groups them into 5b symbols, decodes 12 data symbols (a 2-byte
; header and the CRC-32) to nibbles, feeds them to the shared CRC unit, expects EOP as symbol 13
; and checks the CRC-32 residual (reflected register DEBB20E3, the spec's C704DD7B).
;
; HOST_TX (lane 0): 0xFE when our frame has ended and the reply is awaited; then
;   0x00..0x0F  valid frame of exactly 2 bytes: header bits 11..8 (MessageID << 1 | PortPowerRole)
;   0xFF        no valid frame (timeout, wrong length, no EOP, CRC error)
; Invalid 5b codes are not rejected one by one: they decode to some nibble and fail the CRC.
;
; Registers: r0 = symbol (with a sentinel 1 that falls out after 5 bits) / nibble,
; r1 = scratch, r2 = symbols left (13 .. 1), r3 = event.

r_idle:  WAITEVT 0, 8               ;  0 frame start (lane 3)
r_tx:    WAITEVT 0, 4               ;  1 our frame: each request is answered at +2
         NOP     0                  ;  2
         READEVT                    ;  3
         JNZ     r3, r_tx           ;  4
         LDI     r0, 0xFE           ;  5 our frame is over
         HOST_TX r0                 ;  6
         CODEC_RESET_32             ;  7 lane 3 is idle now
         LDI     r2, 13             ;  8 12 data symbols + EOP
r_sym0:  LDI     r0, 0x10           ;  9 sentinel: carry out after 5 shifts
r_poll:  READEVT                    ; 10 events last 2 cycles
         JZ      r3, r_poll         ; 11
         SHR     r3                 ; 12 1 -> carry 1, r3 0; 2 -> 0, 1; 3 -> 1, 1
         JZ      r3, r_bit          ; 13
         JC      r_fail             ; 14 end before EOP
r_bit:   SHRC    r0                 ; 15 bit into r0[7], carry = sentinel out
         JC      r_sym              ; 16
         JMP     r_poll             ; 17
r_sym:   SHR     r0                 ; 18 r0 = c4..c0 << 3
         SHR     r0                 ; 19
         SHR     r0                 ; 20 r0 = 5b code c
         DJNZ    r2, r_data         ; 21
         ADDI    r0, 243            ; 22 symbol 13 must be EOP (13)
         JNZ     r0, r_fail         ; 23
         CODEC_CRC_LO r1            ; 24 residual DEBB20E3
         ADDI    r1, 0x1D           ; 25
         JNZ     r1, r_fail         ; 26
         CODEC_CRC_HI r1            ; 27
         ADDI    r1, 0xE0           ; 28
         JNZ     r1, r_fail         ; 29
         CODEC_CRC_B2 r1            ; 30
         ADDI    r1, 0x45           ; 31
         JNZ     r1, r_fail         ; 32
         CODEC_CRC_B3 r1            ; 33
         ADDI    r1, 0x22           ; 34
         JNZ     r1, r_fail         ; 35
         JMP     r_idle             ; 36 good: HOST_TX keeps the header nibble
r_fail:  LDI     r0, 0xFF           ; 37
         HOST_TX r0                 ; 38
         JMP     r_idle             ; 39
; 5b -> 4b: n = 2 (c >> 2) + (c & 1), except c >> 1 = 15 (30: 0), 10 (20, 21: 2, 3), 4 (9: 1)
r_data:  MOV     r1, r0             ; 40
         SHR     r0                 ; 41
         SHR     r0                 ; 42 r0 = c >> 2
         SHR     r1                 ; 43 r1 = c >> 1, carry = c & 1
         SHLC    r0                 ; 44 r0 = 2 (c >> 2) + (c & 1)
         ADDI    r1, 241            ; 45
         JZ      r1, r_x15          ; 46
         ADDI    r1, 5              ; 47
         JZ      r1, r_x10          ; 48
         ADDI    r1, 6              ; 49
         JNZ     r1, r_feed         ; 50
r_x4:    ADDI    r0, 252            ; 51 -4
r_feed:  MOV     r1, r2             ; 52
         ADDI    r1, 246            ; 53 r2 = 10: third nibble, header bits 11..8
         JNZ     r1, r_nrep         ; 54
         HOST_TX r0                 ; 55
r_nrep:  LDI     r1, 4              ; 56
r_fl:    SHR     r0                 ; 57 nibble LSB first into the CRC
         CODEC_CRC_RAW              ; 58
         DJNZ    r1, r_fl           ; 59
         JMP     r_sym0             ; 60
r_x15:   ADDI    r0, 250            ; 61 -6, then -4 -4
r_x10:   ADDI    r0, 252            ; 62 -4, then -4
         JMP     r_x4               ; 63
