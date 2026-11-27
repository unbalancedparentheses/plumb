; Plumb ISO 11898 CAN 2.0A / 2.0B Open-Drain 5-Bit Bit-Stuffing Frame Transmitter
; Runs on ONE bidirectional open-drain pad (`uio[0]`, outPin[0]=0 always):
;   - Dominant '0'  => outOe[0] = 1 (pulls CAN bus low)
;   - Recessive '1' => outOe[0] = 0 (releases CAN bus high)
;
; Streams arbitrary CAN 2.0A/2.0B frame bytes (SOF + ID + Control + Payload + CRC-15)
; from Lane 2's Non-Halting 4-Deep Host RX FIFO (`HOST_RX`), performs exact ISO 11898
; 5-bit bit-stuffing on BOTH consecutive 0s (00000 -> stuff 1) and 1s (11111 -> stuff 0)
; at exact 20.000 cycles/bit, then appends unstuffed CRC_DELIM + ACK + ACK_DELIM + 7x EOF!

  SETPIN 0x0, 0x1       ; Open-drain invariant: outPin[0] = 0 always
  SETOE  0x0, 0x1       ; Bus idle = Recessive (1)

can_idle:
  HOST_RX r0            ; Wait for 1st CAN frame byte (starts with SOF=0 in MSB)
  JC can_start
  JMP can_idle

can_start:
  LDI r3, 2             ; No previous bit yet (neither 0 nor 1)
  LDI r2, 0             ; Run length = 0
  LDI r1, 8             ; 8 bits MSB-first per byte
can_bit:
  SHL r0                ; t=18: carry <- MSB (next CAN bit)
  JC bit_one            ; t=19
  ; ---- Transmit Dominant '0' ----
  SETOE 0x1, 0x1        ; t=0: Drive Dominant '0' (OE=1)
  JZ r3, z_same         ; t=1: Was prev bit also 0?
  LDI r3, 0             ; t=2: prev = 0
  LDI r2, 1             ; t=3: runLen = 1
  NOP 6                 ; t=4..10 (7 cyc)
  JMP bit_done          ; t=11 -> bit_done at t=12!
z_same:
  INC r2                ; t=2: runLen++
  LDI r3, 5             ; t=3
  CMPEQ r2, r3          ; t=4
  LDI r3, 0             ; t=5: restore prev = 0 (carry preserved!)
  JC stuff_one          ; t=6: 5 consecutive 0s -> insert stuffed Recessive '1'!
  NOP 3                 ; t=7..10 (4 cyc)
  JMP bit_done          ; t=11 -> bit_done at t=12!
stuff_one:
  NOP 12                ; t=7..19 (13 cyc -> finishes 5th '0' at exact t=20!)
  SETOE 0x0, 0x1        ; t=0': Drive stuffed Recessive '1' (OE=0)!
  LDI r3, 1             ; t=1': prev = 1 (stuffed bit counts toward next run!)
  LDI r2, 1             ; t=2': runLen = 1
  NOP 7                 ; t=3'..10' (8 cyc)
  JMP bit_done          ; t=11' -> bit_done at t=12'!

bit_one:
  ; ---- Transmit Recessive '1' ----
  SETOE 0x0, 0x1        ; t=0: Drive Recessive '1' (OE=0)
  DEC r3                ; t=1: if prev==1 then r3 becomes 0!
  JZ r3, o_same         ; t=2
  LDI r3, 1             ; t=3: prev = 1
  LDI r2, 1             ; t=4: runLen = 1
  NOP 5                 ; t=5..10 (6 cyc)
  JMP bit_done          ; t=11 -> bit_done at t=12!
o_same:
  INC r2                ; t=3: runLen++
  LDI r3, 5             ; t=4
  CMPEQ r2, r3          ; t=5
  LDI r3, 1             ; t=6: restore prev = 1 (carry preserved!)
  JC stuff_zero         ; t=7: 5 consecutive 1s -> insert stuffed Dominant '0'!
  NOP 2                 ; t=8..10 (3 cyc)
  JMP bit_done          ; t=11 -> bit_done at t=12!
stuff_zero:
  NOP 11                ; t=8..19 (12 cyc -> finishes 5th '1' at exact t=20!)
  SETOE 0x1, 0x1        ; t=0': Drive stuffed Dominant '0' (OE=1)!
  LDI r3, 0             ; t=1': prev = 0
  LDI r2, 1             ; t=2': runLen = 1
  NOP 7                 ; t=3'..10' (8 cyc)
  JMP bit_done          ; t=11' -> bit_done at t=12'!

bit_done:
  DEC r1                ; t=12: bits remaining in byte
  JNZ r1, next_in_byte  ; t=13
  HOST_RX r0            ; t=14: pop next CAN byte from live 4-deep FIFO!
  JC load_byte          ; t=15
  ; End of stuffed CAN frame -> emit unstuffed CRC_DELIM + ACK + ACK_DELIM + 7x EOF!
  NOP 3                 ; t=16..19: finish last stuffed bit cell cleanly
  SETOE 0x0, 0x1        ; t=20: Recessive CRC_DELIM..EOF (10 bit-times = 200 cyc)
  NOP 199
  EVTOUT 0x2            ; Signal frame-complete pulse on Event Crossbar!
  JMP can_idle
load_byte:
  LDI r1, 8             ; t=16
  JMP can_bit           ; t=17 -> SHL at t=18, JC at t=19, SETOE at exact t=20!
next_in_byte:
  NOP 2                 ; t=14..16 (3 cyc)
  JMP can_bit           ; t=17 -> SHL at t=18, JC at t=19, SETOE at exact t=20!
