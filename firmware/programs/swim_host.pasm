; Plumb STM8 SWIM debug host, low speed, open drain, 50 MHz (ST UM0470).
; One pad, uio[0] (lane 2 pin 0), pulled up: outOe[0] = 1 pulls SWIM low (outPin[0] stays at its
; reset value 0, and outOe[0] resets to 0, released).
;
; At start, and on op 0x00: the SWIM entry sequence (UM0470 3.2). SWIM low 882 cycles (17.64 us,
; >= 16 us), then 4 pulses at 1 kHz (period 49,989 cycles = 999.78 us: high 24,995, low 24,994)
; and 4 at 2 kHz (24,995 cycles = 499.90 us: high 12,498, low 12,497), so the 1 kHz : 2 kHz ratio
; is 2.0000 +/- 1 cycle; ends released. Then waits for the target's synchronization frame (a low)
; and is ready 0.4 us after it ends (UM0470: released >= 300 ns).
; Host operations (HOST_RX), one at a time:
;   N, b1, b2   (N = 1..16) send a frame of N bits, MSB first, from b1 then b2: the host
;               program builds header 0, command or data bits and parity (UM0470 3.4); b1 and
;               b2 must follow N within 256 cycles (back to back in streaming mode). Then waits
;               for the target's ACK bit and publishes it with HOST_TX (bit 7: 1 = ACK).
;   0x80        receive a data frame from the target (header 1, 8 bits, parity), answer it with
;               an ACK bit, and publish the byte with HOST_TX.
;   0x00        the entry sequence again.
; Low-speed bits: 138 cycles = 2.76 us = 22 SWIM clocks of 7.97 MHz (UM0470: 22 clocks of
; HSI/2 = 8 MHz, 2.75 us): a 0 is low 125 cycles (2.50 us = 20 clocks), a 1 low 13 cycles
; (0.26 us; 2 clocks = 0.25 us). Target bits are sampled 68 cycles (1.36 us) after their
; falling edge (the target decodes <= 8 samples low at 8 MHz as 1, >= 9 as 0: 1.125 us).
; Not done: no timeouts (a missing target stalls the lane until a soft reset); parity of
; received bytes not checked (always ACKed); high-speed bit format not supported.
; Registers: r0:r3 = frame bits, r1 = pulse / bit count, r2 = delay / constant.

sw_entry:
        LDI     r1, 5               ;  0 the activation low, then 4 pulses
        LDI     r2, 5               ;  1 activation low 5 x 176 cycles
        JMP     sw_sl               ;  2
sw_sp:
        SETOE   0x0, 0x1            ;  3 1 kHz pulse: high
        LDI     r2, 142             ;  4
sw_sh:
        NOP     174                 ;  5 142 x 176 = 24,992
        DJNZ    r2, sw_sh           ;  6
        LDI     r2, 142             ;  7 high 24,995 cycles
sw_sl:
        SETOE   0x1, 0x1            ;  8 low
sw_sw:
        NOP     174                 ;  9 142 x 176 (activation: 5 x 176)
        DJNZ    r2, sw_sw           ; 10
        DJNZ    r1, sw_sp           ; 11 low 24,994 cycles
        LDI     r1, 4               ; 12 (pulse 4 is 1 cycle longer: 49,990)
sw_fp:
        SETOE   0x0, 0x1            ; 13 2 kHz pulse: high
        LDI     r2, 49              ; 14
sw_fh:
        NOP     253                 ; 15 49 x 255 = 12,495
        DJNZ    r2, sw_fh           ; 16
        LDI     r2, 49              ; 17 high 12,498 cycles
        SETOE   0x1, 0x1            ; 18 low
sw_fl:
        NOP     253                 ; 19
        DJNZ    r2, sw_fl           ; 20
        DJNZ    r1, sw_fp           ; 21 low 12,497 cycles
        SETOE   0x0, 0x1            ; 22 released: the sequence ends at 1
        WAITPIN_FALL 0              ; 23 synchronization frame from the target
        WAITPIN_RISE 0, 20          ; 24 ends; line released >= 300 ns
sw_op:
        HOST_RX r1                  ; 25 operation
        JC      sw_have             ; 26
        JMP     sw_op               ; 27
sw_have:
        JZ      r1, sw_entry        ; 28 0x00: entry sequence
        LDI     r2, 0x80            ; 29
        CMPLT   r1, r2              ; 30 1..0x7F: send a frame
        JC      sw_send             ; 31
        LDI     r1, 9               ; 32 0x80: receive (header + 8 bits)
sw_rb:
        WAITPIN_FALL 0, 66          ; 33 target bit starts
        INBIT   r3, 0, 0, 0, 1      ; 34 sampled 68 cycles after the falling edge, MSB first
        DJNZ    r1, sw_rb           ; 35 r3 = b7..b0 (the header shifted out)
        WAITPIN_FALL 0, 145         ; 36 parity bit; its 138-cycle bit time ends
        OUTBIT  r2, 0, 12, 1, 1     ; 37 ACK, a 1 bit: r2 bit 7 = 1 pulls low for 13 cycles
        SETOE   0x0, 0x1            ; 38
        JMP     sw_tx               ; 39
sw_send:
        NOP     255                 ; 40 let b1 and b2 arrive
        HOST_RX r0                  ; 41 first 8 bits
        HOST_RX r3                  ; 42 next 8 bits
        SHL     r3                  ; 43
        SHLC    r0                  ; 44 carry <- first bit; {r0:r3} shifted left
sw_cell:
        SETOE   0x1, 0x1            ; 45 t=0: bit starts low
        JC      sw_c1               ; 46 t=1
        NOP     122                 ; 47 t=2..124
        SETOE   0x0, 0x1            ; 48 t=125: a 0 released after 2.50 us
        NOP     2                   ; 49 t=126..128
        JMP     sw_nb               ; 50 t=129
sw_c1:
        NOP     10                  ; 51 t=2..12
        SETOE   0x0, 0x1            ; 52 t=13: a 1 released after 0.26 us
        NOP     115                 ; 53 t=14..129
sw_nb:
        DEC     r1                  ; 54 t=130
        JZ      r1, sw_fin          ; 55 t=131
        SHL     r3                  ; 56 t=132
        SHLC    r0                  ; 57 t=133: carry <- next bit
        NOP     2                   ; 58 t=134..136
        JMP     sw_cell             ; 59 t=137 -> next bit at 138
sw_fin:
        WAITPIN_FALL 0, 66          ; 60 the target's ACK bit
        INBIT   r3, 0, 0, 0, 0      ; 61 r3 bit 7 = 1: ACK, 0: NACK
sw_tx:
        HOST_TX r3                  ; 62
        JMP     sw_op               ; 63
