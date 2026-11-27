; Lane 0: Zero-suppressed Event Crossbar nibble streamer for 10BASE-T Ethernet
  LDI r1, 21
w_0:
  NOP 255
  DJNZ r1, w_0
  NOP 215
  EVTOUT 0x2          ; nib[0] = 0x2 at t=5614
  LDI r1, 2
w_1:
  NOP 255
  DJNZ r1, w_1
  NOP 83
  EVTOUT 0x5          ; nib[3] = 0x5 at t=6214
  NOP 198
  EVTOUT 0xC          ; nib[4] = 0xC at t=6414
  NOP 198
  EVTOUT 0x4          ; nib[5] = 0x4 at t=6614
  NOP 198
  EVTOUT 0x5          ; nib[6] = 0x5 at t=6814
  NOP 198
  EVTOUT 0x5          ; nib[7] = 0x5 at t=7014
  NOP 198
  EVTOUT 0xD          ; nib[8] = 0xD at t=7214
  NOP 198
  EVTOUT 0x4          ; nib[9] = 0x4 at t=7414
  NOP 198
  EVTOUT 0x2          ; nib[10] = 0x2 at t=7614
  NOP 198
  EVTOUT 0x4          ; nib[11] = 0x4 at t=7814
  NOP 198
  EVTOUT 0x8          ; nib[12] = 0x8 at t=8014
  LDI r1, 3
w_11:
  NOP 255
  DJNZ r1, w_11
  NOP 26
  EVTOUT 0x5          ; nib[16] = 0x5 at t=8814
  NOP 198
  EVTOUT 0x4          ; nib[17] = 0x4 at t=9014
  LDI r1, 3
w_13:
  NOP 255
  DJNZ r1, w_13
  NOP 226
  EVTOUT 0x2          ; nib[22] = 0x2 at t=10014
  NOP 198
  EVTOUT 0x2          ; nib[23] = 0x2 at t=10214
  LDI r1, 2
w_15:
  NOP 255
  DJNZ r1, w_15
  NOP 83
  EVTOUT 0x1          ; nib[26] = 0x1 at t=10814
  LDI r1, 5
w_16:
  NOP 255
  DJNZ r1, w_16
  NOP 112
  EVTOUT 0x4          ; nib[33] = 0x4 at t=12214
  NOP 198
  EVTOUT 0x1          ; nib[34] = 0x1 at t=12414
  NOP 198
  EVTOUT 0x1          ; nib[35] = 0x1 at t=12614
  NOP 198
  EVTOUT 0x6          ; nib[36] = 0x6 at t=12814
  NOP 198
  EVTOUT 0x6          ; nib[37] = 0x6 at t=13014
  NOP 198
  EVTOUT 0x8          ; nib[38] = 0x8 at t=13214
done:
  JMP done
