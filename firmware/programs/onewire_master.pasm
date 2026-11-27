; Plumb Dallas 1-Wire (DS18B20) Single-Pin Bidirectional Open-Drain Master
; Runs completely on ONE bidirectional pad (`uio[0]`, open-drain via outOe[0], outPin[0]=0)!
;
; Transaction flow:
;   1. Wait for command byte from HOST_RX (r0)
;   2. Emit 1-Wire Reset pulse (DQ pulled low 32 cyc, released high)
;   3. Sample slave Presence Pulse (DQ == 0 -> fire EVTOUT 1!)
;   4. Write 8-bit command byte LSB-first (Write-1 = short 3-cyc low, Write-0 = long 13-cyc low)
;   5. Read 8-bit response byte LSB-first from slave (2-cyc low initiate, sample at +4 cyc)
;   6. Publish recovered slave byte via HOST_TX!

        SETPIN  0x0, 0x1            ; open-drain invariant: outPin[0] = 0 always
        SETOE   0x0, 0x1            ; release DQ high (pull-up idle)

ow_wait:
        HOST_RX r0                  ; wait for 1-Wire command byte to write
        JC      ow_reset
        JMP     ow_wait

ow_reset:
        ; 1) 1-Wire Reset Pulse: pull DQ low for 32 cycles, release high
        SETOE   0x1, 0x1            ; DQ = 0 (OE=1)
        NOP     31                  ; 32 cycles low
        SETOE   0x0, 0x1            ; release DQ high
        NOP     9                   ; wait 10 cycles for slave presence pulse
        LDI     r2, 0
        INBIT   r2, 0, 0, 0, 1      ; sample DQ -> r2[0] (0 = presence detected!)
        JNZ     r2, ow_no_pres
        EVTOUT  1                   ; notify peers/monitor: 1-Wire slave present!
ow_no_pres:
        NOP     15                  ; wait for presence pulse to finish

        ; 2) Write 8 bits LSB-first (16-cycle time slots)
        LDI     r1, 8
ow_wloop:
        SETOE   0x1, 0x1            ; (1) pull DQ low to start write slot
        SHR     r0                  ; (2) carry <- LSB
        JC      ow_w1               ; (3)
        ; Write-0 slot: hold DQ low for 12 cycles, release for 4 cycles
        NOP     8                   ; (4..12)
        SETOE   0x0, 0x1            ; (13) release DQ high
        NOP     1                   ; (14..15)
        DJNZ    r1, ow_wloop        ; (16)
        JMP     ow_read_start
ow_w1:
        ; Write-1 slot: release DQ at cycle 4 (short 3-cyc low), stay high 13 cycles
        SETOE   0x0, 0x1            ; (4) release DQ high
        NOP     10                  ; (5..15)
        DJNZ    r1, ow_wloop        ; (16)

        ; 3) Read 8 bits LSB-first from 1-Wire slave (16-cycle time slots)
ow_read_start:
        NOP     3                   ; inter-byte guard
        LDI     r2, 0
        LDI     r1, 8
ow_rloop:
        SETOE   0x1, 0x1            ; (1) initiate read slot (pull DQ low 2 cyc)
        NOP     0                   ; (2)
        SETOE   0x0, 0x1            ; (3) release DQ for slave to drive
        NOP     2                   ; (4..6) slave settles
        INBIT   r2, 0, 0, 0, 0      ; (7) sample DQ -> MSB of r2 (shifts right, LSB-first!)
        NOP     7                   ; (8..15) slot recovery
        DJNZ    r1, ow_rloop        ; (16)

        HOST_TX r2                  ; publish 8-bit slave read byte to host!
        JMP     ow_wait
