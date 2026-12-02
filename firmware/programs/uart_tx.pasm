; Plumb UART TX (8N1) Firmware
; Sends byte from Host RX mailbox (or 0xA5 fallback if none loaded) on pin 0.
; Bit period: 8 cycles/bit (exact, cycle-locked).

        SETPIN  1, 1                ; idle high (set before enabling: no low glitch)
        SETOE   1, 1                ; enable TX output pin 0
        DELAY   3                   ; brief idle period
wait_byte:
        HOST_RX r0                  ; load byte from host mailbox; carry = valid
        JC      send_frame          ; if valid, transmit it
        JMP     wait_byte

send_frame:
        LDI     r1, 8               ; 8 data bits
        SETPIN  0, 1                ; START bit (0)
        DELAY   6                   ; 1 + 6 + 1(next) = 8 cycles exact!
tx_loop:
        OUTBIT  r0, 0, 6, 0, 0      ; LSB -> pin 0, delay=6 (7 cyc)
        DJNZ    r1, tx_loop         ; 1 cyc -> 8 cycles/bit exact!
        SETPIN  1, 1                ; STOP bit (1)
        DELAY   7                   ; 8 cycles stop bit
        JMP     wait_byte
