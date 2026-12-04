; Harness probe (NOT a CEC implementation): on any host byte, wait 17.5 ms, send a start bit
; (3.5 ms low, 4.5 ms period) and ten logical 1s (0.5 ms low, 2.5 ms period): frame 0xFF,
; EOM 1, ACK 1 = a broadcast poll from address 15. Then HOST_TX 0x04.
        SETPIN  0x0, 0x1
        SETOE   0x0, 0x1
wait:
        HOST_RX r0
        JC      go
        JMP     wait
go:
        LDI     r2, 35
s1:     LDI     r3, 250
s1i:    NOP     98
        DJNZ    r3, s1i
        DJNZ    r2, s1
        SETOE   0x1, 0x1
        LDI     r2, 7
s2:     LDI     r3, 250
s2i:    NOP     98
        DJNZ    r3, s2i
        DJNZ    r2, s2
        SETOE   0x0, 0x1
        LDI     r2, 2
s3:     LDI     r3, 250
s3i:    NOP     98
        DJNZ    r3, s3i
        DJNZ    r2, s3
        LDI     r1, 10
bit:    SETOE   0x1, 0x1
        LDI     r2, 1
s4:     LDI     r3, 250
s4i:    NOP     98
        DJNZ    r3, s4i
        DJNZ    r2, s4
        SETOE   0x0, 0x1
        LDI     r2, 4
s5:     LDI     r3, 250
s5i:    NOP     98
        DJNZ    r3, s5i
        DJNZ    r2, s5
        DJNZ    r1, bit
        LDI     r0, 4
        HOST_TX r0
        JMP     wait
