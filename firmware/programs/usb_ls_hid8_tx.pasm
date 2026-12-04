; Plumb Low-Speed USB 1.1 Full 8-Byte HID Boot Keyboard Report Transmitter (`usb_ls_hid8_tx.pasm`)
; Runs on Lane 3, routed via Pin Crossbar onto physical uio[0]=D+, uio[1]=D-!
; Fits in EXACTLY 64/64 lane instructions!
;
; Driven by Lane 2 (`usb_ls_rx.pasm`) over the Inter-Lane Event Crossbar:
;   - Event 1 (mask 0x1): Spec-valid USB ACK handshake (`SYNC + PID=0xD2` in one 16-bit pass + EOP)
;   - Event 2 (mask 0x2): Full 8-byte USB 1.1 HID Boot Keyboard Report (`DATA1`):
;       `SYNC + PID=0x4B + [0x02(LShift), 0x00, Keycode(HOST_RX), 0x00, 0x00, 0x00, 0x00, 0x00]`
;       `+ ~CRC16_lo + ~CRC16_hi + EOP`
;       with hardware NRZI, reflected CRC16 (residue == 0xB001), and automatic bit-stuffing!
;
; The program starts at tx_release with the bus not driven: SETPIN J presets the output latch
; to J before the first SETOE, so the first packet's driven stretch starts in J (idle), never
; SE0. (The latch resets to 0 = SE0; driving it before the SYNC put a 10-cycle SE0 on the bus
; that a host reads as an end of packet; sigrok reported "SYNC ERROR".) After a packet, tx_eop
; jumps here, so the same SETPIN J is the EOP's J bit. The EVTOUT 4 at start-up is a 1-cycle
; pulse while Lane 2 is not in WAITEVT, so it is ignored.

tx_release:
        SETPIN  0x2, 0x3            ; J: EOP J bit (1 bit-time) / start-up latch preset
        NOP     31                  ; 33 cyc of J
        SETOE   0x0, 0x3            ; Hi-Z!
        EVTOUT  4                   ; re-arm Lane 2 USB RX!

tx_idle:
        WAITEVT 0, 0x3              ; wait for Event 1 (ACK) or Event 2 (DATA1 8-byte HID)
        READEVT                     ; r3 = 1 (ACK) or 2 (DATA1)
        DEC     r3                  ; r3 = 0 (ACK) or 1 (DATA1)
        SETOE   0x3, 0x3            ; claim D+/D-, driving the J preset (idle) until the SYNC
        CODEC_RESET                 ; nrzi=J(1), onesCnt=0, CRC=0xFFFF
        LDI     r2, 0x80            ; USB SYNC byte (NRZI from J -> K J K J K J K K!)
        LDI     r1, 16              ; ACK sends SYNC(0x80)+PID(0xD2) in one 16-bit pass!
        LDI     r0, 0xD2            ; ACK PID
        JZ      r3, tx_bit_now      ; if ACK, launch immediately (r2=0 after 16 bits -> EOP!)
        LDI     r1, 8               ; DATA1 sends SYNC (8 bits) -> stage 10 (DATA1 PID)
        LDI     r0, 10              ; falls through tx_bit (13 cyc) into the first SYNC bit

; 33-cyc/bit NRZI + CRC16 + Bit-Stuffing core (1.515 Mbit/s at 50 MHz)
; DJNZ is at cyc 20 -> dispatcher budget = 13 cycles (21..33) -> SETPIN at 38 (33 cyc)
tx_bit:
        NOP     12                  ; cyc 21..33 (13 cyc)
tx_bit_now:
        SHR     r0                  ; cyc 1
        SHRC    r2                  ; cyc 2
        CODEC_FEED                  ; cyc 3
tx_drive_bit:
        JC      tx_j                ; cyc 4
        SETPIN  0x1, 0x3            ; cyc 5 drive K  <-- EXACT 33-CYC GRID
        JMP     tx_after            ; cyc 6
tx_j:
        SETPIN  0x2, 0x3            ; cyc 5 drive J  <-- EXACT 33-CYC GRID
        NOP     0                   ; cyc 6
tx_after:
        SHR     r3                  ; cyc 7 carry <- stuffReq (clears r3=0)
        JC      tx_do_stuff         ; cyc 8
        NOP     10                  ; cyc 9..19 (11 cyc)
        DJNZ    r1, tx_bit          ; cyc 20 -> loops via NOP 12 (13 cyc) -> SETPIN at 38

        ; Exact 13-cycle inter-byte dispatcher (cycles 21..33 -> SETPIN at 38).
        ; Cycle numbers in the comments below are from the old 24-cycle layout: add 9.
        JZ      r2, tx_eop          ; cyc 12: stage 0 -> EOP!
        DEC     r2                  ; cyc 13: r2 = next stage (0=CRC, 8=Byte0, 9=PID, 6=Key)
        JZ      r2, st_crc          ; cyc 14
        MOV     r0, r2              ; cyc 15: save next stage in r0
        LDI     r1, 8               ; cyc 16: shared 8-bit count for all data bytes!
        ADDI    r2, 0xF8            ; cyc 17: r2 - 8 == 0 -> Byte 0 (after DATA1 PID)!
        JZ      r2, st_byte0        ; cyc 18
        DEC     r2                  ; cyc 19: r2 - 9 == 0 -> DATA1 PID!
        JZ      r2, st_pid          ; cyc 20
        ADDI    r2, 3               ; cyc 21: r2 - 6 == 0 -> Byte 2 (live HID keycode)!
        JZ      r2, st_key          ; cyc 22
        LDI     r2, 0x00            ; cyc 23: Bytes 1, 3, 4, 5, 6, 7 = 0x00
        JMP     tx_bit_now          ; cyc 24 -> SETPIN at 29 (24.000 cyc EXACT!)

st_key:                             ; arrives at cyc 23!
        HOST_RX r2                  ; cyc 23: Byte 2 = live HID keycode from host!
        JMP     tx_bit_now          ; cyc 24 -> SETPIN at 29 (24.000 cyc EXACT!)

st_pid:                             ; arrives at cyc 21!
        LDI     r2, 0x4B            ; cyc 21: DATA1 PID (r0 = 9 already!)
        NOP     1                   ; cyc 22..23
        JMP     tx_bit_now          ; cyc 24 -> SETPIN at 29 (on the grid)

st_byte0:                           ; arrives at cyc 19! (r2 is ALREADY 0x00 = HID modifier byte!)
        NOP     2                   ; cyc 19..21 (3 cyc)
        CODEC_RESET                 ; cyc 22: reset CRC16 = 0xFFFF (PID excluded!)
        CODEC_STUFF_BIT             ; cyc 23: restore nrzi=K(0) matching end of DATA1 PID!
        JMP     tx_bit_now          ; cyc 24 -> SETPIN at 29 (24.000 cyc EXACT!)

st_crc:                             ; arrives at cyc 15!
        NOP     3                   ; cyc 15..18 (4 cyc)
        CODEC_CRC_LO r2             ; cyc 19
        NOT     r2                  ; cyc 20
        CODEC_CRC_HI r0             ; cyc 21
        NOT     r0                  ; cyc 22
        LDI     r1, 16              ; cyc 23: 16 bits (~crc_lo then ~crc_hi), leaves r2=0 -> EOP!
        JMP     tx_bit_now          ; cyc 24 -> SETPIN at 29 (24.000 cyc EXACT!)

tx_do_stuff:                        ; arrives at cyc 9!
        NOP     25                  ; cyc 9..34 (26 cyc)
        CODEC_STUFF_BIT             ; cyc 35
        JMP     tx_drive_bit        ; cyc 36 -> JC(37) -> SETPIN(38) (33 cyc)

tx_eop:                             ; arrives at cyc 13!
        NOP     15                  ; cyc 13..28 (16 cyc) -> SE0 at cyc 29 (24.000 cyc EXACT!)
        SETPIN  0x0, 0x3            ; cyc 29: SE0
        NOP     63                  ; 64 cyc
        JMP     tx_release          ; 2 bit-times SE0 (66 cyc), then J at tx_release
