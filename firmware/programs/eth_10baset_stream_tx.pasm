; Lane 2: Non-Halting Live-Streaming 10BASE-T Ethernet MAC+PHY Transmitter!
; Streams ARBITRARY-LENGTH, ARBITRARY-PAYLOAD Ethernet II / IPv4 / UDP / ARP frames
; from the RP2350 host via Plumb's Non-Halting 4-Deep Streaming Host FIFO (stream_en=1)
; with ZERO pause and ZERO jitter at exact 10.000 Mbps (T_HALF = 25 cyc @ 50 MHz)!
;
; Wiring: TX+ = uio[0] (pin 0), TX- = uio[1] (pin 1)
; Pre-load first 3..4 frame bytes into Lane 2 FIFO, enable stream_en=1 & lanes 2+3,
; then stream remaining frame bytes over ui_in[6:5] while running (64 cyc/B vs 400 cyc/B wire!).
; When FIFO drains, Lane 2 hands off seamlessly via EVTOUT 0x8 to Lane 3 for live HW CRC-32 FCS!

  SETOE 0x3, 0x3        ; Enable TX+ (pin 0) and TX- (pin 1)
  SETPIN 0x0, 0x3       ; Idle LOW/LOW
  LDI r0, 0x08          ; Codec mode = 0x08 (IEEE 802.3 Manchester)
  CODEC_MODE r0
  CODEC_RESET           ; nrziState = 1
  LDI r2, 8             ; 7x 0x55 Preamble + 1x 0xD5 SFD (then r2=0 -> live stream!)
  LDI r0, 0x55          ; First preamble byte ready
tx_byte:
  LDI r1, 8             ; 8 bits LSB-first per byte
bit_loop:
  SHR r0                ; carry = b
  CODEC_FEED            ; steps HW IEEE 802.3 CRC-32 once! carry = ~b, nrziState -> 0
  JC b0_path
  SETPIN 0x2, 0x3       ; t=0: b==1 1st half: TX+=0, TX-=1
  NOP 22                ; t=1..23 (23 cyc)
  CODEC_FEED            ; t=24: restores nrziState -> 1 (holds CRC-32!)
  SETPIN 0x1, 0x3       ; t=25: b==1 2nd half: TX+=1, TX-=0
  JMP bit_next          ; t=26
b0_path:
  SETPIN 0x1, 0x3       ; t=0: b==0 1st half: TX+=1, TX-=0
  NOP 22                ; t=1..23 (23 cyc)
  CODEC_FEED            ; t=24: restores nrziState -> 1 (holds CRC-32!)
  SETPIN 0x2, 0x3       ; t=25: b==0 2nd half: TX+=0, TX-=1
  NOP 0                 ; t=26: equalize branch cycles
bit_next:
  LDI r3, 1             ; t=27
  CMPEQ r1, r3          ; t=28
  JC bit_last           ; t=29
  NOP 15                ; t=30..45 (16 cyc)
  DJNZ r1, bit_loop     ; t=46 -> SHR 47, FEED 48, JC 49, SETPIN 50 (+25 exact!)
bit_last:
  JZ r2, stream_next    ; t=30: if r2==0, stream next dynamic byte from FIFO!
  DEC r2                ; t=31: 8->7..2 (0x55), 2->1 (0xD5), 1->0 (frame byte 0!)
  JZ r2, first_frame    ; t=32
  LDI r3, 1             ; t=33
  CMPEQ r2, r3          ; t=34
  JC is_sfd             ; t=35
  LDI r0, 0x55          ; t=36: next Preamble byte
  NOP 7                 ; t=37..44 (8 cyc)
  JMP tx_byte           ; t=45 -> tx_byte at t=46!
is_sfd:
  LDI r0, 0xD5          ; t=36: SFD byte (0xD5)
  NOP 7                 ; t=37..44 (8 cyc)
  JMP tx_byte           ; t=45 -> tx_byte at t=46!
first_frame:
  CODEC_RESET_32        ; t=33: init HW IEEE 802.3 CRC-32 (0xFFFFFFFF, 0xEDB88320)!
  HOST_RX r0            ; t=34: pop byte 0 from non-halting FIFO
  JC frame_ok           ; t=35
  JMP end_frame         ; t=36 (empty frame guard)
frame_ok:
  NOP 8                 ; t=36..44 (9 cyc)
  JMP tx_byte           ; t=45 -> tx_byte at t=46!
stream_next:
  HOST_RX r0            ; t=31: pop next dynamic byte from live non-halting FIFO!
  JC stream_ok          ; t=32
end_frame:
  EVTOUT 0x8            ; t=33: wake Lane 3 for live 4-byte HW CRC-32 FCS!
  NOP 14                ; t=34..48 (15 cyc: hold last half-bit cleanly!)
  SETOE 0x0, 0x3        ; t=49: release TX+/TX- 1 cycle before Lane 3 drives at t=50!
done:
  JMP done
stream_ok:
  NOP 11                ; t=33..44 (12 cyc)
  JMP tx_byte           ; t=45 -> tx_byte at t=46!
