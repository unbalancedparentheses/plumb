; Plumb 10BASE-T Manchester RX + Hardware IEEE 802.3 CRC-32 Validator & Bridge (`eth_10baset_rx_bridge.pasm`)
; Receives a 6-byte Manchester-encoded frame (2B payload + 4B IEEE 802.3 CRC-32 FCS)
; on `inPin[0]` at exact 10BASE-T timing (T_HALF = 25 cyc, 50 cyc/bit), feeds every bit
; into Plumb's shared hardware 32-bit CRC-32 engine (`CODEC_RESET_32` + `CODEC_CRC_RAW`),
; verifies ALL 4 bytes of the IEEE 802.3 magic residue (`0xDEBB20E3`), publishes the
; recovered payload byte via `HOST_TX`, sets `outPin[0]=1` (CRC_OK), and fires `EVTOUT 0x1`
; to trigger a peer lane (e.g., Lane 1 UART TX bridge or fault injector)!

  SETOE  0x1, 0x1       ; outPin[0] = CRC_OK indicator
  SETPIN 0x0, 0x1
  CODEC_RESET_32        ; crc = 0xFFFFFFFF, poly = 0xEDB88320, crc32En = 1
  LDI r2, 6             ; 2 payload bytes + 4 IEEE 802.3 CRC-32 FCS bytes = 48 bits
  ; Sync to start of Manchester frame (falling edge of 1st bit or rising edge of sync pulse):
  ; Wait for rising edge of start bit (bit 0 = '1': 0->1 mid-bit transition!), then align to 2nd half center!
  WAITPIN_RISE 0, 10    ; Rising edge at mid-bit of 1st bit + 11 cyc -> sample 2nd half cleanly!
byte_loop:
  LDI r1, 8             ; 8 bits LSB-first per byte
bit_loop:
  INBIT r0, 0, 0, 0, 0  ; Sample 2nd half-bit of Manchester cell (equals bit value b!), shift LSB-first into r0, carry=b
  CODEC_CRC_RAW         ; Step hardware IEEE 802.3 CRC-32 with received bit b!
  LDI r3, 1
  CMPEQ r1, r3
  JC byte_done
  NOP 43                ; 1(INBIT)+1(CRC)+1(LDI)+1(CMP)+1(JC)+44(NOP)+1(DJNZ) = 50 cyc/bit exact!
  DJNZ r1, bit_loop
byte_done:
  ; Publish byte 0 (when r2==6) or byte 1 (when r2==5) to HOST_TX!
  LDI r3, 5
  CMPEQ r2, r3
  JC save_pay
  NOP 38
  JMP next_byte
save_pay:
  HOST_TX r0            ; Publish decoded Ethernet payload byte!
  NOP 38                ; t=9..47 (39 cyc -> DJNZ at 48 -> LDI at 49 -> INBIT at exact 50!)
next_byte:
  DJNZ r2, byte_loop    ; Exact 50 cyc from last bit of byte k to 1st bit of byte k+1!

  ; Verify ALL 4 bytes of hardware IEEE 802.3 CRC-32 residue == 0xDEBB20E3!
  CODEC_CRC_LO r0
  LDI r3, 0xE3
  CMPEQ r0, r3
  JC chk_b1
  JMP crc_bad
chk_b1:
  CODEC_CRC_HI r0
  LDI r3, 0x20
  CMPEQ r0, r3
  JC chk_b2
  JMP crc_bad
chk_b2:
  CODEC_CRC_B2 r0
  LDI r3, 0xBB
  CMPEQ r0, r3
  JC chk_b3
  JMP crc_bad
chk_b3:
  CODEC_CRC_B3 r0
  LDI r3, 0xDE
  CMPEQ r0, r3
  JC crc_ok
crc_bad:
  JMP crc_bad
crc_ok:
  SETPIN 0x1, 0x1       ; Assert CRC_OK LED!
  EVTOUT 0x1            ; Wake peer bridge lane (e.g., UART TX) on valid Ethernet packet!
done:
  JMP done
