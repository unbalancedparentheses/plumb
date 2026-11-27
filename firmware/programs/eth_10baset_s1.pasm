; Lane 1: Zero-suppressed Event Crossbar nibble streamer for 10BASE-T Ethernet
  LDI r1, 52
w_0:
  NOP 255
  DJNZ r1, w_0
  NOP 48
  EVTOUT 0xC          ; nib[39] = 0xC at t=13414
  NOP 198
  EVTOUT 0xA          ; nib[40] = 0xA at t=13614
  LDI r1, 4
w_2:
  NOP 255
  DJNZ r1, w_2
  NOP 169
  EVTOUT 0x2          ; nib[46] = 0x2 at t=14814
  NOP 255
  NOP 142
  EVTOUT 0xA          ; nib[48] = 0xA at t=15214
  LDI r1, 4
w_4:
  NOP 255
  DJNZ r1, w_4
  NOP 169
  EVTOUT 0x1          ; nib[54] = 0x1 at t=16414
  LDI r1, 2
w_5:
  NOP 255
  DJNZ r1, w_5
  NOP 83
  EVTOUT 0x1          ; nib[57] = 0x1 at t=17014
  LDI r1, 3
w_6:
  NOP 255
  DJNZ r1, w_6
  NOP 26
  EVTOUT 0x1          ; nib[61] = 0x1 at t=17814
  LDI r1, 3
w_7:
  NOP 255
  DJNZ r1, w_7
  NOP 226
  EVTOUT 0xE          ; nib[66] = 0xE at t=18814
  NOP 255
  NOP 142
  EVTOUT 0x4          ; nib[68] = 0x4 at t=19214
  NOP 198
  EVTOUT 0xE          ; nib[69] = 0xE at t=19414
  NOP 198
  EVTOUT 0x4          ; nib[70] = 0x4 at t=19614
  NOP 198
  EVTOUT 0x1          ; nib[71] = 0x1 at t=19814
  NOP 255
  NOP 142
  EVTOUT 0x5          ; nib[73] = 0x5 at t=20214
  NOP 198
  EVTOUT 0xC          ; nib[74] = 0xC at t=20414
  NOP 198
  EVTOUT 0x4          ; nib[75] = 0x4 at t=20614
  NOP 198
  EVTOUT 0x5          ; nib[76] = 0x5 at t=20814
  NOP 198
  EVTOUT 0x5          ; nib[77] = 0x5 at t=21014
  NOP 198
  EVTOUT 0xD          ; nib[78] = 0xD at t=21214
  NOP 198
  EVTOUT 0x4          ; nib[79] = 0x4 at t=21414
  NOP 198
  EVTOUT 0x2          ; nib[80] = 0x2 at t=21614
  NOP 198
  EVTOUT 0x4          ; nib[81] = 0x4 at t=21814
done:
  JMP done
