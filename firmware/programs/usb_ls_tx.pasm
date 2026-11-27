; Plumb Low-Speed USB 1.1 Differential Packet Transmitter (`usb_ls_tx.pasm`)
; Runs on Lane 3, routed via Pin Crossbar onto physical uio[0]=D+, uio[1]=D-!
; Bit period: 24.000 cycles/bit exact (zero jitter across normal bits, bit-stuffing,
; byte boundaries, CRC16 bytes, and EOP!). Fits in 61/64 lane instructions!
;
; Driven by Lane 2 (`usb_ls_rx.pasm`) over the Inter-Lane Event Crossbar:
;   - Event 1 (mask 0x1): Transmit spec-valid USB ACK handshake (`SYNC + PID=0xD2 + EOP`)
;   - Event 2 (mask 0x2): Transmit spec-valid USB DATA1 HID report packet:
;       `SYNC + PID=0x4B + Payload(HOST_RX) + ~CRC16_lo + ~CRC16_hi + EOP`
;       with hardware NRZI encoding, hardware reflected CRC16 (0xA001, init 0xFFFF),
;       and automatic USB bit-stuffing after 6 consecutive 1s!
;   - Releases D+/D- to Hi-Z (`SETOE 0x0, 0x3`) immediately after EOP and fires `EVTOUT 4`!

        ; Shared codec is initialized by Lane 2 (`usb_ls_rx.pasm`) for USB CRC16 + NRZI + Stuff.
tx_idle:
        WAITEVT 0, 0x3              ; block until Event 1 (ACK) or Event 2 (DATA1)
        READEVT                     ; r3 = evt_bus (1 = ACK, 2 = DATA1)
        DEC     r3                  ; r3 = 0 if ACK, 1 if DATA1 (preserved across SYNC!)

        ; Claim USB differential pair D+/D- and transmit 8-bit SYNC (K J K J K J K K)
        SETOE   0x3, 0x3            ; drive D+ and D-
        LDI     r1, 3               ; 3 pairs of (K, J) = 6 bits
sync_pair:
        SETPIN  0x1, 0x3            ; K (D+=1, D-=0)
        NOP     22                  ; 1 + 23 = 24 cyc
        SETPIN  0x2, 0x3            ; J (D+=0, D-=1)
        NOP     21                  ; 1 + 22 + 1(DJNZ) = 24 cyc
        DJNZ    r1, sync_pair
        SETPIN  0x1, 0x3            ; SYNC bits 6 & 7: K, K (48 cyc total)
        NOP     34                  ; 1(SETPIN) + 35(NOP) + 7(setup) + 5(to tx_bit SETPIN) = 48 cyc!

        ; Initialize codec: CRC=0xFFFF, nrziState=0 (K, matching end of SYNC!), onesCnt=0
        CODEC_RESET                 ; (1)
        CODEC_STUFF_BIT             ; (2) toggle nrziState 1(J) -> 0(K) without touching CRC
        LDI     r1, 8               ; (3)
        JZ      r3, prep_ack        ; (4) r3 == 0 -> ACK, r3 == 1 -> DATA1
        LDI     r2, 0x4B            ; (5) USB DATA1 PID (0x4B)
        LDI     r0, 1               ; (6) after 8 shifts, r2 <- 1 -> stage_payload!
        JMP     tx_bit_now          ; (7)

prep_ack:
        LDI     r2, 0xD2            ; (5) USB ACK PID (0xD2)
        LDI     r0, 0               ; (6) after 8 shifts, r2 <- 0 -> tx_eop!
        JMP     tx_bit_now          ; (7)

; ---------------------------------------------------------------------------
; Zero-jitter 24-cycle/bit NRZI + CRC16 + Bit-Stuffing transmitter
; Shifts 16-bit pair (r0, r2) right LSB-first.
;   - 8 bits with r0 = nextStage -> shifts out r2, leaves r2 = nextStage!
;   - 16 bits with (r0 = ~crc_hi, r2 = ~crc_lo) -> shifts out CRC16, leaves r2 = 0!
; ---------------------------------------------------------------------------
tx_bit:
        NOP     8                   ; (16..24 = 9 cyc) matches 9-cyc inter-byte dispatch!
tx_bit_now:
        SHR     r0                  ; (1) carry <- r0[0]
        SHRC    r2                  ; (2) r2 <- {carry, r2[7:1]}, carry <- r2[0]
        CODEC_FEED                  ; (3) carry <- nrziOut, r3[0] <- stuffReq
tx_drive_bit:
        JC      tx_j                ; (4)
        SETPIN  0x1, 0x3            ; (5) drive K (nrzi=0)  <-- EXACT 24-CYC GRID
        JMP     tx_after            ; (6)
tx_j:
        SETPIN  0x2, 0x3            ; (5) drive J (nrzi=1)  <-- EXACT 24-CYC GRID
        NOP     0                   ; (6)
tx_after:
        SHR     r3                  ; (7) carry <- stuffReq (also clears r3 to 0!)
        JC      tx_do_stuff         ; (8)
        NOP     5                   ; (9..14 = 6 cyc)
        DJNZ    r1, tx_bit          ; (15) -> loops via NOP 8 (9 cyc) -> SETPIN at 15+9+5 = 29 (24 cyc EXACT!)

        ; Inter-byte dispatcher (runs in exactly 9 cycles after DJNZ fall-through!)
        JZ      r2, tx_eop          ; (16) r2 == 0 -> done (ACK or CRC16 finished)!
        DEC     r2                  ; (17)
        JZ      r2, stage_payload   ; (18) r2 was 1 -> DATA1 PID finished!

        ; Stage 2 -> 3: Payload finished! Send 16-bit complemented hardware CRC16!
        CODEC_CRC_LO r2             ; (19)
        NOT     r2                  ; (20) r2 = ~crc[7:0]
        CODEC_CRC_HI r0             ; (21)
        NOT     r0                  ; (22) r0 = ~crc[15:8]
        LDI     r1, 16              ; (23) 16 bits total (~crc_lo then ~crc_hi)
        JMP     tx_bit_now          ; (24) -> SETPIN at 24+5 = 29 (29-5 = 24 cyc EXACT!)

stage_payload:
        CODEC_RESET                 ; (19) reset CRC16 = 0xFFFF (PID is excluded from CRC!)
        CODEC_STUFF_BIT             ; (20) restore nrziState = 0 (K, exact end of PID=0x4B!)
        HOST_RX r2                  ; (21) load HID keyboard payload byte from host mailbox
        LDI     r0, 2               ; (22) after 8 shifts, r2 <- 2 -> CRC16 stage!
        LDI     r1, 8               ; (23) 8 payload bits
        JMP     tx_bit_now          ; (24) -> SETPIN at 24+5 = 29 (29-5 = 24 cyc EXACT!)

tx_do_stuff:
        NOP     16                  ; (9..25 = 17 cyc)
        CODEC_STUFF_BIT             ; (26) toggle NRZI without modifying CRC16!
        JMP     tx_drive_bit        ; (27) -> JC(28) -> SETPIN(29) (29-5 = 24 cyc EXACT!)

tx_eop:
        NOP     11                  ; (17..28 = 12 cyc) -> SE0 starts at cycle 29 (24 cyc EXACT!)
        SETPIN  0x0, 0x3            ; (29) SE0 (D+=0, D-=0)
        NOP     46                  ; 2 full bit-times of SE0 (48 cyc total)
        SETPIN  0x2, 0x3            ; J idle (1 bit-time before Hi-Z)
        NOP     22                  ; 24 cyc of J
        SETOE   0x0, 0x3            ; release D+/D- to Hi-Z!
        EVTOUT  4                   ; notify Lane 2 (`usb_ls_rx.pasm`) to re-arm RX!
        JMP     tx_idle
