; Plumb Low-Speed USB 1.1 Differential Packet Transmitter (`usb_ls_tx.pasm`)
; Runs on Lane 3, routed via Pin Crossbar onto physical uio[0]=D+, uio[1]=D-!
; Bit period: 33 cycles/bit exact (1.515 Mbit/s at 50 MHz) (zero jitter across normal bits, bit-stuffing,
; byte boundaries, CRC16 bytes, and EOP!). Fits in 63/64 lane instructions.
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

        ; Claim USB differential pair D+/D- and transmit 8-bit SYNC (K J K J K J K K).
        ; Preset the output latch to J first: it resets to 0 (SE0), and driving SE0 before the
        ; SYNC is a false end of packet on the bus.
        SETPIN  0x2, 0x3            ; J (idle), not yet driven
        SETOE   0x3, 0x3            ; drive D+ and D- (J until the first SYNC K)
        LDI     r1, 3               ; 3 pairs of (K, J) = 6 bits
sync_pair:
        SETPIN  0x1, 0x3            ; K (D+=1, D-=0)
        NOP     31                  ; 1 + 32 = 33 cyc
        SETPIN  0x2, 0x3            ; J (D+=0, D-=1)
        NOP     30                  ; 1 + 31 + 1(DJNZ) = 33 cyc
        DJNZ    r1, sync_pair
        SETPIN  0x1, 0x3            ; SYNC bits 6 & 7: K, K (48 cyc total)
        NOP     53                  ; 1(SETPIN) + 54(NOP) + 6(setup) + 5(to tx_bit SETPIN) = 66 cyc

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
; Zero-jitter 33-cycle/bit NRZI + CRC16 + Bit-Stuffing transmitter
; Shifts 16-bit pair (r0, r2) right LSB-first.
;   - 8 bits with r0 = nextStage -> shifts out r2, leaves r2 = nextStage!
;   - 16 bits with (r0 = ~crc_hi, r2 = ~crc_lo) -> shifts out CRC16, leaves r2 = 0!
; ---------------------------------------------------------------------------
tx_bit:
        NOP     17                  ; (16..33 = 18 cyc) matches 18-cyc inter-byte dispatch
tx_bit_now:
        SHR     r0                  ; (1) carry <- r0[0]
        SHRC    r2                  ; (2) r2 <- {carry, r2[7:1]}, carry <- r2[0]
        CODEC_FEED                  ; (3) carry <- nrziOut, r3[0] <- stuffReq
tx_drive_bit:
        JC      tx_j                ; (4)
        SETPIN  0x1, 0x3            ; (5) drive K (nrzi=0)  <-- EXACT 33-CYC GRID
        JMP     tx_after            ; (6)
tx_j:
        SETPIN  0x2, 0x3            ; (5) drive J (nrzi=1)  <-- EXACT 33-CYC GRID
        NOP     0                   ; (6)
tx_after:
        SHR     r3                  ; (7) carry <- stuffReq (also clears r3 to 0!)
        JC      tx_do_stuff         ; (8)
        NOP     5                   ; (9..14 = 6 cyc)
        DJNZ    r1, tx_bit          ; (15) -> loops via NOP 17 (18 cyc) -> SETPIN at 15+18+5 = 38 (33 cyc)

        ; Inter-byte dispatcher (runs in exactly 18 cycles after DJNZ fall-through)
        NOP     8                   ; (16..24) pad the dispatcher to the 33-cycle grid
        JZ      r2, tx_eop          ; (25) r2 == 0 -> done (ACK or CRC16 finished)!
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
        NOP     25                  ; (9..34 = 26 cyc)
        CODEC_STUFF_BIT             ; (35) toggle NRZI without modifying CRC16!
        JMP     tx_drive_bit        ; (36) -> JC(37) -> SETPIN(38) (38-5 = 33 cyc)

tx_eop:
        NOP     11                  ; (26..37 = 12 cyc) -> SE0 starts at cycle 38 (33 cyc)
        SETPIN  0x0, 0x3            ; (29) SE0 (D+=0, D-=0)
        NOP     64                  ; 2 full bit-times of SE0 (66 cyc total)
        SETPIN  0x2, 0x3            ; J idle (1 bit-time before Hi-Z)
        NOP     31                  ; 33 cyc of J
        SETOE   0x0, 0x3            ; release D+/D- to Hi-Z!
        EVTOUT  4                   ; notify Lane 2 (`usb_ls_rx.pasm`) to re-arm RX!
        JMP     tx_idle
