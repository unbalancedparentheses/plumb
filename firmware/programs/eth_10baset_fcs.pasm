; Lane 3: Zero-suppressed Event Crossbar nibble streamer for 10BASE-T Ethernet
  LDI r1, 85
w_0:
  NOP 255
  DJNZ r1, w_0
  NOP 167
  EVTOUT 0x1          ; nib[82] = 0x1 at t=22014
  NOP 198
  EVTOUT 0x2          ; nib[83] = 0x2 at t=22214
  LDI r2, 4
  WAITEVT 0x8          ; t=27207: Seamless handoff from Lane 2!
  NOP 0                ; t=27208: align so 1st SETPIN fires at exact 27225!
fcs_byte:
  LDI r3, 4
  CMPEQ r2, r3
  JC f0
  LDI r3, 3
  CMPEQ r2, r3
  JC f1
  LDI r3, 2
  CMPEQ r2, r3
  JC f2
  CODEC_CRC_B3 r0      ; Byte 3 of HW IEEE 802.3 CRC-32
  JMP finv
f0:
  CODEC_CRC_LO r0      ; Byte 0 of HW IEEE 802.3 CRC-32
  NOP 5
  JMP finv
f1:
  CODEC_CRC_HI r0      ; Byte 1 of HW IEEE 802.3 CRC-32
  NOP 2
  JMP finv
f2:
  CODEC_CRC_B2 r0      ; Byte 2 of HW IEEE 802.3 CRC-32
  NOP 0
finv:
  NOT r0               ; IEEE 802.3 complements CRC-32 before transmitting LSB-first!
  LDI r1, 8
fbit:
  SHR r0
  JC fb1
  SETPIN 0x1, 0x3      ; b==0 1st half: TX+=1, TX-=0
  SETOE 0x3, 0x3       ; enable TX+/TX- cleanly (after Lane 2 released at 27224!)
  NOP 22
  SETPIN 0x2, 0x3      ; b==0 2nd half: TX+=0, TX-=1
  JMP fnext
fb1:
  SETPIN 0x2, 0x3      ; b==1 1st half: TX+=0, TX-=1
  SETOE 0x3, 0x3       ; enable TX+/TX- cleanly (after Lane 2 released at 27224!)
  NOP 22
  SETPIN 0x1, 0x3      ; b==1 2nd half: TX+=1, TX-=0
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
  ; TP_IDL: 10BASE-T End-of-Packet (TX+=1, TX-=0 for 2.5 bit-times, then idle 00)
  NOP 18
  SETPIN 0x1, 0x3
  NOP 120
  SETPIN 0x0, 0x3
fdone:
  JMP fdone
