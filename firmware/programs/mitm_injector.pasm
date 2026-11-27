; Plumb MitM / Fault-Injection Demo — Lane 1 (Deterministic Fault Injector)
; Paired with Lane 0 (`uart_rx.pasm`), which fires 1-cycle `EVTOUT 1` upon decoding a frame!
; Lane 1 arms on `WAITEVT 1` (zero-jitter, cycle-exact wake-up), injects a deterministic
; 4-cycle inverted fault glitch onto the downstream bus, increments fault counter, and reports via HOST_TX.

        SETOE   0x1, 0x1            ; drive downstream wire on pin 0
        SETPIN  0x1, 0x1            ; hold downstream idle high
        LDI     r2, 0               ; fault counter
mitm_wait:
        WAITEVT 1                   ; stall until Event Crossbar channel 0 pulse arrives!
        ; Deterministic fault glitch on exact next cycle: pull low for 4 cycles
        SETPIN  0x0, 0x1
        DELAY   3
        SETPIN  0x1, 0x1
        INC     r2
        HOST_TX r2
        JMP     mitm_wait
