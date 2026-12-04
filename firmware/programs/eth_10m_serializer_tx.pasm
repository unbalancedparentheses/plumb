; SPIKE: 10BASE-T at line rate through the hardware serializer (PlumbEthTxStep).
; Lane 0 hands the serializer one byte per HOST_TX, exactly every 40 cycles (one byte at
; 10 Mbit/s with h1=3, h2=2 at 50 MHz). The serializer adds preamble/SFD, Manchester, the FCS
; and TP_IDL; the frame ends when the lane stops feeding it.
; Frame: broadcast dst, src 02:50:4C:55:4D:42 ("\x02PLUMB"), EtherType 0x88B5 (local
; experimental), 46-byte payload 00 01 02 .. 2D. 60 bytes + FCS.
  LDI r0, 0xFF
  LDI r2, 5
  LDI r1, 0
  HOST_TX r0          ; byte 0 starts the frame: 64 preamble/SFD bit times (320 cycles) follow
  NOP 255
  NOP 82              ; byte 1 at +340 cycles: the window is [+321, +360] after byte 0
dst:
  HOST_TX r0          ; bytes 1..5 (FF)
  NOP 37
  DJNZ r2, dst        ; 40 cycles per byte
  LDI r0, 0x02
  HOST_TX r0
  NOP 37
  LDI r0, 0x50
  HOST_TX r0
  NOP 37
  LDI r0, 0x4C
  HOST_TX r0
  NOP 37
  LDI r0, 0x55
  HOST_TX r0
  NOP 37
  LDI r0, 0x4D
  HOST_TX r0
  NOP 37
  LDI r0, 0x42
  HOST_TX r0
  NOP 37
  LDI r0, 0x88
  HOST_TX r0
  NOP 37
  LDI r0, 0xB5
  HOST_TX r0
  LDI r2, 46
  NOP 37
pay:
  HOST_TX r1          ; payload byte = counter
  INC r1
  NOP 36
  DJNZ r2, pay        ; 40 cycles per byte
done:
  JMP done
