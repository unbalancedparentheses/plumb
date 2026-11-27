; Plumb Hardware Manchester Transmitter (`manchester_tx.pasm`)
; Exercises Plumb's Shared Hardware Codec in Manchester Mode (`mode = 0x08`)!
; IEEE 802.3 Manchester: bit 0 -> (1, 0) falling edge; bit 1 -> (0, 1) rising edge.
; Half-bit period = 8 cycles (full bit = 16 cycles exact).
; Sends a 1-bit sync preamble (1 -> 0, 1) followed by 8 LSB-first Manchester-coded data bits.

        LDI     r0, 0x08            ; Codec mode b3 = Manchester enable!
        CODEC_MODE r0
        SETOE   0x1, 0x1            ; drive pin 0
        SETPIN  0x0, 0x1            ; idle LOW

m_wait:
        HOST_RX r0                  ; wait for byte to transmit
        JC      m_start
        JMP     m_wait

m_start:
        CODEC_RESET                 ; nrziState = 1 (half-bit phase 0: out = b ^ 1 = ~b)
        ; Start-of-Frame pulse: HIGH for 8 cycles, LOW for 8 cycles (receiver syncs on rising edge!)
        SETPIN  0x1, 0x1            ; (1) rising SOF edge
        NOP     6                   ; (2..8) 8 cycles HIGH
        SETPIN  0x0, 0x1            ; (9)
        NOP     5                   ; (10..15)
        LDI     r1, 8               ; (16) 8 data bits

m_bit:
        ; First half-bit: out = ~bit via hardware CODEC_FEED (toggles codec phase 1 -> 0)
        MOV     r2, r0              ; (1) preserve current LSB in r2
        SHR     r0                  ; (2) carry <- bit
        CODEC_FEED                  ; (3) carry <- bit ^ 1 (~bit), toggles phase
        JC      m_h1_hi             ; (4)
        SETPIN  0x0, 0x1            ; (5) drive 0
        JMP     m_h1_wait           ; (6)
m_h1_hi:
        SETPIN  0x1, 0x1            ; (5) drive 1
        NOP     0                   ; (6)
m_h1_wait:
        NOP     2                   ; (7..9 = 3 cyc)

        ; Second half-bit: out = bit via hardware CODEC_FEED (toggles codec phase 0 -> 1)
        SHR     r2                  ; (10) restore carry <- bit
        CODEC_FEED                  ; (11) carry <- bit ^ 0 (bit), toggles phase back to 1
        JC      m_h2_hi             ; (12)
        SETPIN  0x0, 0x1            ; (13) drive 0 (exact 8 cycles after cycle 5!)
        JMP     m_h2_wait           ; (14)
m_h2_hi:
        SETPIN  0x1, 0x1            ; (13) drive 1 (exact 8 cycles after cycle 5!)
        NOP     0                   ; (14)
m_h2_wait:
        NOP     0                   ; (15)
        DJNZ    r1, m_bit           ; (16) -> next half-bit 1 at 16+5 = 21 (8 cyc exact!)

        NOP     6                   ; finish final half-bit
        SETPIN  0x0, 0x1            ; return to idle LOW
        JMP     m_wait
