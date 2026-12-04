; Plumb Dallas/Maxim 1-Wire master (DS18B20 and friends), standard speed at 50 MHz.
; One bidirectional open-drain pad, uio[0] (lane 2 pin 0): outPin[0] = 0 always, outOe[0] = 1
; pulls DQ low, outOe[0] = 0 releases it to the 4.7 kOhm pull-up.
;
; Transaction, for each command byte from HOST_RX:
;   1. Reset: DQ low 25,000 cycles (500 us; min 480), release.
;   2. Presence: DQ sampled 3,500 cycles (70 us) after release; low = a slave answered,
;      EVTOUT 1. Then 20,600 more cycles (412 us): DQ stays released 482 us in all (min 480;
;      the margin keeps the first slot clear of the end of the presence window).
;   3. 16 time slots of 3,500 cycles (70 us; min 60), LSB first: the command byte, then 8 read
;      slots. Every slot pulls DQ low for 300 cycles (6 us); a 0 keeps it low to 3,200 cycles
;      (64 us; write-0 low 60..120 us), a 1 or a read slot releases it at 6 us (write-1 low
;      1..15 us). DQ is sampled at 650 cycles (13 us; must be within 15 us). Recovery between
;      slots 300 cycles (6 us; min 1).
;   4. The last 8 samples, the byte read from the slave, go out with HOST_TX.
; The command byte is inverted into r0 and shifted out into the output enable (OUTBIT), so a
; 1 releases DQ; after 8 slots r0 is 0 and the next 8 slots are read slots.

        SETPIN  0x0, 0x1            ;  0 open drain: outPin[0] = 0 always
        SETOE   0x0, 0x1            ;  1 release DQ (idle high)

ow_wait:
        HOST_RX r0                  ;  2 command byte
        JC      ow_reset            ;  3
        JMP     ow_wait             ;  4

ow_reset:
        SETOE   0x1, 0x1            ;  5 DQ low: reset pulse
        LDI     r3, 250             ;  6
rst_lo:
        NOP     98                  ;  7
        DJNZ    r3, rst_lo          ;  8 250 x 100 cycles
        SETOE   0x0, 0x1            ;  9 release DQ
        LDI     r3, 35              ; 10
pd_wait:
        NOP     98                  ; 11
        DJNZ    r3, pd_wait         ; 12 35 x 100 cycles
        INBIT   r2, 0, 0, 1, 0      ; 13 peek DQ: carry = 0 if a slave pulls it low
        JC      no_pres             ; 14
        EVTOUT  0x1                 ; 15 presence pulse seen
no_pres:
        LDI     r3, 206             ; 16
rst_hi:
        NOP     98                  ; 17
        DJNZ    r3, rst_hi          ; 18 206 x 100 cycles

        NOT     r0                  ; 19 OUTBIT puts ~bit on the output enable
        LDI     r1, 16              ; 20 8 write slots + 8 read slots
slot:                               ;    cycle 0 of a slot
        SETOE   0x1, 0x1            ; 21 0: DQ low
        NOP     255                 ; 22 1..256
        NOP     42                  ; 23 257..299
        OUTBIT  r0, 0, 63, 1, 0     ; 24 300: a 1 or a read slot releases DQ (6 us low)
        NOP     255                 ; 25 364..619
        NOP     29                  ; 26 620..649
        INBIT   r2, 0, 0, 0, 0      ; 27 650: sample DQ (13 us), LSB first into r2
        LDI     r3, 25              ; 28 651
slot_lo:
        NOP     98                  ; 29
        DJNZ    r3, slot_lo         ; 30 25 x 100 cycles: 652..3151
        NOP     47                  ; 31 3152..3199
        SETOE   0x0, 0x1            ; 32 3200: release DQ (a 0 is 64 us low)
        NOP     255                 ; 33 3201..3456: recovery
        NOP     41                  ; 34 3457..3498
        DJNZ    r1, slot            ; 35 3499 -> next slot at 3500 (70 us)
        HOST_TX r2                  ; 36 byte read from the slave
        JMP     ow_wait             ; 37
