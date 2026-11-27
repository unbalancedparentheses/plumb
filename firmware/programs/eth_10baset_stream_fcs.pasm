; Lane 3: Live-Streaming 10BASE-T Hardware IEEE 802.3 CRC-32 FCS + TP_IDL Finisher
; Pairs with `eth_10baset_stream_tx.pasm` (Lane 2). Waits for `EVTOUT 0x8` from Lane 2
; when the live non-halting FIFO drains, seamlessly takes over TX+/TX- (uio[5:4])
; with 0 cycles bus contention, transmits all 4 complemented hardware CRC-32 bytes
; LSB-first at exact T_HALF=25 cyc/half-bit, emits TP_IDL, and re-arms for next packet!

wait_fcs:
  SETOE 0x0, 0x3        ; Keep uio[5:4] Hi-Z while Lane 2 transmits frame
  SETPIN 0x0, 0x3
  LDI r2, 4             ; 4 FCS bytes
  WAITEVT 0x8           ; Wake at t=34 on EVTOUT 0x8 (t=33) from Lane 2!
fcs_byte:
  LDI r3, 4             ; t=35 (1st byte)
  CMPEQ r2, r3          ; t=36
  JC f0                 ; t=37
  LDI r3, 3
  CMPEQ r2, r3
  JC f1
  LDI r3, 2
  CMPEQ r2, r3
  JC f2
  CODEC_CRC_B3 r0       ; Byte 3 of HW IEEE 802.3 CRC-32
  JMP finv
f0:
  CODEC_CRC_LO r0       ; t=38: Byte 0 of HW IEEE 802.3 CRC-32
  NOP 5                 ; t=39..44 (6 cyc -> finv at t=46 -> SETPIN at exact t=50!)
  JMP finv              ; t=45 -> NOT 46, LDI 47, SHR 48, JC 49, SETPIN 50!
f1:
  CODEC_CRC_HI r0       ; Byte 1 of HW IEEE 802.3 CRC-32
  NOP 2
  JMP finv
f2:
  CODEC_CRC_B2 r0       ; Byte 2 of HW IEEE 802.3 CRC-32
  NOP 0
finv:
  NOT r0                ; IEEE 802.3 complements CRC-32 before transmitting LSB-first!
  LDI r1, 8
fbit:
  SHR r0
  JC fb1
  SETPIN 0x1, 0x3       ; b==0 1st half: TX+=1, TX-=0
  SETOE 0x3, 0x3        ; Enable TX+/TX- cleanly (after Lane 2 released!)
  NOP 22
  SETPIN 0x2, 0x3       ; b==0 2nd half: TX+=0, TX-=1
  JMP fnext
fb1:
  SETPIN 0x2, 0x3       ; b==1 1st half: TX+=0, TX-=1
  SETOE 0x3, 0x3
  NOP 22
  SETPIN 0x1, 0x3       ; b==1 2nd half: TX+=1, TX-=0
  NOP 0
fnext:
  LDI r3, 1
  CMPEQ r1, r3
  JC flast
  NOP 16
  DJNZ r1, fbit
flast:
  NOP 3
  DJNZ r2, fcs_byte
  ; TP_IDL: 10BASE-T End-of-Packet (TX+=1, TX-=0 for 2.5 bit-times, then idle & re-arm!)
  NOP 18
  SETPIN 0x1, 0x3
  NOP 120
  SETPIN 0x0, 0x3
  JMP wait_fcs
