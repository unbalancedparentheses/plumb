; Plumb ARM Serial Wire Debug (SWD) host
; Run on lane 2 or 3, the lanes whose output enables reach the uio pads. With the identity
; crossbar on lane 2: pin 0 = SWDIO = uio[0] (out, oe and in), pin 1 = SWCLK = uio[1].
;
; Every SWD bit is a 9-cycle cell (5.56 MHz SWCLK at 50 MHz): SWCLK low for 4 cycles, high for 5.
; The host drives SWDIO while SWCLK is low and the target samples it on the rising edge; the
; target drives SWDIO after a rising edge and the lane samples it late in the following low phase.
; SWCLK rests low between commands, so the host can pace commands at any rate (SWD is static).
;
; Commands from HOST_RX (the host does the sequencing):
;   n (1..255), then n bytes: clock out 8*n bits, LSB first, SWDIO driven
;                             (line reset, dormant/selection sequences, TARGETSEL, idle cycles)
;   0, then request byte:     read transaction: request (8 bits), turnaround (SWDIO released),
;                             3-bit ACK sampled and published as ACK<<5 (OK = 0x20).
;                             ACK /= OK: turnaround, SWDIO driven high again, back to commands.
;                             ACK == OK: for each of 4 data bytes, wait for a token byte (any
;                             value), clock in 8 bits LSB first and publish the byte; wait for a
;                             token, clock in parity and publish it as bit 7 (0x00 / 0x80), then
;                             turnaround and SWDIO driven high again.
; The host reads each published byte (cfg-mode readback) before it sends the next token.

        SETPIN  0x1, 0x3            ; SWDIO=1, SWCLK=0 before the drivers are enabled
        SETOE   0x3, 0x3            ; drive SWDIO and SWCLK
cmd:
        HOST_RX r2                  ; command byte
        JC      have
        JMP     cmd
have:
        MOV     r3, r2              ; r3 = 0 for a read transaction, n for a raw write
        JNZ     r2, bytes
        LDI     r2, 1               ; read: one request byte
bytes:
        HOST_RX r0
        JC      gotb
        JMP     bytes
gotb:
        LDI     r1, 8
wbit:
        OUTBIT  r0, 0, 1, 0, 0      ; SWDIO = r0[0] (LSB first), SWCLK low, 2 cycles
        SETPIN  0x2, 0x2            ; SWCLK rising: target samples SWDIO
        DELAY   3
        SETPIN  0x0, 0x2            ; SWCLK falling
        DJNZ    r1, wbit
        DJNZ    r2, bytes
        JNZ     r3, cmd             ; raw write done
        ; ---- read transaction: turnaround ----
        SETOE   0x0, 0x1            ; release SWDIO
        DELAY   1
        SETPIN  0x2, 0x2            ; turnaround clock: target takes the line
        DELAY   3
        SETPIN  0x0, 0x2
        LDI     r1, 3
ack:
        INBIT   r0, 0, 1, 0, 0      ; sample ACK bit into r0[7] (LSB first), 2 cycles
        SETPIN  0x2, 0x2
        DELAY   3
        SETPIN  0x0, 0x2
        DJNZ    r1, ack
        HOST_TX r0                  ; publish ACK << 5
        LDI     r1, 0x20
        CMPEQ   r0, r1              ; carry = (ACK == OK)
        JC      ok
tail:
        DELAY   1
        SETPIN  0x2, 0x2            ; turnaround clock: target lets go of the line
        DELAY   3
        SETPIN  0x1, 0x3            ; SWCLK low, SWDIO value 1
        SETOE   0x1, 0x1            ; drive SWDIO again
        HOST_TX r0                  ; publish ACK << 5 (failed ACK) or parity status
        JMP     cmd
ok:
        LDI     r2, 4               ; 4 data bytes
dbyte:
        HOST_RX r3                  ; token: host has read the last published byte
        JC      dgo
        JMP     dbyte
dgo:
        LDI     r1, 8
dbit:
        INBIT   r0, 0, 1, 0, 0      ; sample data bit into r0[7] (LSB first), 2 cycles
        SETPIN  0x2, 0x2
        DELAY   3
        SETPIN  0x0, 0x2
        DJNZ    r1, dbit
        HOST_TX r0                  ; publish data byte
        DJNZ    r2, dbyte
ptok:
        HOST_RX r3                  ; token for the last data byte
        JC      par
        JMP     ptok
par:
        LDI     r0, 0
        INBIT   r0, 0, 1, 0, 0      ; sample parity into r0[7]
        SETPIN  0x2, 0x2
        DELAY   3
        SETPIN  0x0, 0x2
        JMP     tail
