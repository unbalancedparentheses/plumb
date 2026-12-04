; Blind trial: Intel LPC (Low Pin Count) host, LAD lane. See docs/blind-trial/lpc/INTERFACE.md.
;
; Two lanes run together:
;   lane 2 (this file)          drives LAD[3:0] = uio[3:0] (pins 0..3 = LAD0..LAD3) and
;                               sequences every clock the host drives (START .. TAR).
;   lane 3 (blind_lpc_clk.pasm) drives LCLK = uio[4], LFRAME# = uio[5], LRESET# = uio[6],
;                               reads LAD through the input crossbar, and runs the
;                               peripheral-driven part (SYNC, read DATA, TAR, abort).
;
; One LPC clock = one LCLK pulse, made by lane 3 when this lane asks for it with an event:
;   EVTOUT 1                    plain clock, LFRAME# high
;   EVTOUT 3, EVTOUT 2          START clock, LFRAME# low
;   EVTOUT 5, EVTOUT 4          hand-off after TAR, read cycle  (lane 3 runs SYNC, DATA, TAR)
;   EVTOUT 7, EVTOUT 6          hand-off after TAR, write cycle (lane 3 runs SYNC, TAR)
; Lane 3 answers the hand-off with a 2-cycle event: 8 ready, 10 error SYNC, 12 abort.
; LAD is set while LCLK is low; DELAY D after a request covers lane 3's pulse, so LAD never
; changes before LCLK has fallen again. LCLK stays low while this lane waits for host bytes.
;
; Host bytes (HOST_RX FIFO of lane 2):
;   C = (CYCTYPE+DIR) << 4: 0x00 I/O read, 0x20 I/O write, 0x40 memory read, 0x60 memory write
;   then the address, most significant byte first (2 bytes for I/O, 4 for memory),
;   then, for writes, the data byte.
; Reports (HOST_TX of lane 2): 0x00 when a cycle starts, then 0x08 ready, 0x0A error SYNC,
; 0x0C aborted. Read data and the abort nibble are published by lane 3.

        .equ    D 8                 ; wait after a clock request (lane 3 pulse ends within it)
        .equ    XD 16               ; wait after the hand-off answer (abort tail of lane 3)

        SETPIN  0xF, 0xF            ; LAD = 1111
        SETOE   0xF, 0xF            ; the host owns LAD while idle
cmd:
        HOST_RX r2                  ; command byte
        JC      have
        JMP     cmd
have:
        HOST_TX r1                  ; r1 is 0 here (every loop below ends with DJNZ r1): busy
        SETPIN  0x0, 0xF            ; START = 0000
        EVTOUT  3
        EVTOUT  2                   ; START clock, LFRAME# low
        DELAY   D
        MOV     r0, r2              ; r0[7:4] = CYCTYPE + DIR
        SHL     r2
        SHL     r2                  ; carry = memory; r2 != 0 iff write
        LDI     r3, 5               ; memory: 4 address bytes (DJNZ also counts the CYCTYPE)
        JC      m
        LDI     r3, 3               ; I/O: 2 address bytes
m:
        LDI     r1, 1               ; one nibble (CYCTYPE) from r0
nib:                                ; drive r0[7:4] on LAD3..LAD0 for one clock, r0 <<= 4
        OUTBIT  r0, 3, 0, 0, 1
        OUTBIT  r0, 2, 0, 0, 1
        OUTBIT  r0, 1, 0, 0, 1
        OUTBIT  r0, 0, 0, 0, 1
        EVTOUT  1
        DELAY   D
        DJNZ    r1, nib
        DJNZ    r3, abyte           ; next address byte, most significant nibble first
        JZ      r2, tar             ; read: no data phase from the host
wdat:
        HOST_RX r0                  ; write data byte
        JC      wd2
        JMP     wdat
wd2:
        LDI     r1, 2
dnib:                               ; data goes least significant nibble first
        OUTBIT  r0, 0
        OUTBIT  r0, 1
        OUTBIT  r0, 2
        OUTBIT  r0, 3
        EVTOUT  1
        DELAY   D
        DJNZ    r1, dnib
tar:
        SETPIN  0xF, 0xF            ; TAR clock 1: drive 1111
        EVTOUT  1
        DELAY   D
        SETOE   0x0, 0xF            ; TAR clock 2: release LAD (pull-ups keep it 1111)
        EVTOUT  1
        DELAY   D
        JNZ     r2, hw
        EVTOUT  5
        EVTOUT  4                   ; hand-off, read
        JMP     done
hw:
        EVTOUT  7
        EVTOUT  6                   ; hand-off, write
done:
        WAITEVT 0, 8                ; lane 3: SYNC phase over (or abort clock 4 is next)
        READEVT                     ; r3 = 8 ready, 10 error, 12 abort
        SETOE   0xF, 0xF            ; the host drives LAD = 1111 again
        HOST_TX r3                  ; status
        DELAY   XD                  ; let lane 3 finish and return to its clock loop
        JMP     cmd
abyte:
        HOST_RX r0
        JC      ab2
        JMP     abyte
ab2:
        LDI     r1, 2
        JMP     nib
