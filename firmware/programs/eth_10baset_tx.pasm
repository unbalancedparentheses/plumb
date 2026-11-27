; Lane 2: 10BASE-T Ethernet Manchester + Hardware IEEE 802.3 CRC-32 PHY Engine
; Drives differential TX+ = uio[0] (pin 0), TX- = uio[1] (pin 1)
; Exact T_HALF = 25 cycles/half-bit (50 cycles/bit, 200 cycles/nibble) across ALL 60 frame bytes!
  SETOE 0x3, 0x3       ; Enable TX+ (pin 0) and TX- (pin 1)
  SETPIN 0x0, 0x3      ; Idle LOW/LOW
  LDI r0, 0x08         ; Codec mode = 0x08 (IEEE 802.3 Manchester)
  CODEC_MODE r0
  CODEC_RESET          ; nrziState = 1
  LDI r2, 136          ; 16 nibbles (Preamble+SFD) + 120 nibbles (60B frame) = 136 nibbles
next_nib:
  LDI r3, 122          ; r2 >= 122 (136..122): 15x 0x5 (7B 0x55 Preamble + SFD low nibble 5)
  CMPLT r2, r3
  JC c_sfd
  LDI r0, 0x5
  NOP 9
  JMP tx_nib
c_sfd:
  LDI r3, 121          ; r2 == 121: SFD high nibble 0xD
  CMPEQ r2, r3
  JC is_sfd
  LDI r3, 109          ; r2 >= 109 (120..109): 12x 0xF (6B Broadcast Dst MAC ff:ff:ff:ff:ff:ff)
  CMPLT r2, r3
  JC is_stream
  LDI r3, 120          ; r2 == 120: start of Ethernet frame -> initialize HW IEEE 802.3 CRC-32!
  CMPEQ r2, r3
  JC do_r32
  LDI r0, 0xF
  NOP 0
  JMP tx_nib
do_r32:
  CODEC_RESET_32       ; crc = 0xFFFFFFFF, poly = 0xEDB88320, crc32En = 1!
  LDI r0, 0xF
  JMP tx_nib
is_sfd:
  LDI r0, 0xD
  NOP 6
  JMP tx_nib
is_stream:
  READEVT              ; r2 = 108..1: 108 nibbles (54B) streamed via zero-suppressed Event Crossbar!
  MOV r0, r3
  NOP 3
tx_nib:
  LDI r1, 4            ; 4 bits LSB-first per nibble
bit_loop:
  SHR r0               ; carry = b
  CODEC_FEED           ; steps HW IEEE 802.3 CRC-32 once! carry = ~b, nrziState -> 0
  JC b0_path
  SETPIN 0x2, 0x3      ; b==1 1st half: TX+=0, TX-=1
  NOP 22               ; 23 cyc -> 2nd half at exact +25 cycles!
  CODEC_FEED           ; restores nrziState -> 1 (holds CRC-32!)
  SETPIN 0x1, 0x3      ; b==1 2nd half: TX+=1, TX-=0
  JMP bit_next
b0_path:
  SETPIN 0x1, 0x3      ; b==0 1st half: TX+=1, TX-=0
  NOP 22               ; 23 cyc -> 2nd half at exact +25 cycles!
  CODEC_FEED           ; restores nrziState -> 1 (holds CRC-32!)
  SETPIN 0x2, 0x3      ; b==0 2nd half: TX+=0, TX-=1
  NOP 0                ; equalize cycle count
bit_next:
  LDI r3, 1
  CMPEQ r1, r3
  JC bit_last
  NOP 15
  DJNZ r1, bit_loop
bit_last:
  DJNZ r2, next_nib
  ; Frame 60B complete! Signal Lane 3 now, hold last half-bit to exact +25, then release TX+/TX-!
  EVTOUT 0x8           ; t=27206: wake Lane 3 (sees evt at 27207!)
  NOP 16               ; t=27207..27223: hold last half-bit (0,1) cleanly!
  SETOE 0x0, 0x3       ; t=27224: release TX+/TX- 1 cycle before Lane 3 takes over at 27225!
done:
  JMP done
