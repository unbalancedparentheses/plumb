; Plumb Low-Speed USB 1.1 Differential Receiver & PID Decoder (`usb_ls_rx.pasm`)
; Runs on Lane 2 (reads physical uio[0]=D+, uio[1]=D-; never drives bus).
; Bit period: 33 cycles/bit (1.515 Mbit/s at the 50 MHz chip clock, +1.0%, inside USB's
; +/-1.5% low-speed tolerance; adjustable via BIT_NOP).
;
; Protocol Flow (USB 1.1 Control + Interrupt IN Enumeration):
;   1. Wait for Start-of-Packet (D- falling edge J -> K)
;   2. Sample final K bit of SYNC (t = 7.5 bit times) via CODEC_NRZI_DEC to sync rxNrzi=K
;   3. Decode 8-bit USB PID LSB-first using hardware CODEC_NRZI_DEC
;   4. Publish decoded PID byte to HOST_TX for verification
;   5. Wait for EOP (SE0: D+=0 & D-=0) and bus return to J idle (D-=1)
;   6. Dispatch over Inter-Lane Event Crossbar to Lane 3 (`usb_ls_tx.pasm`):
;        - PID == 0xC3 (DATA0): fire EVTOUT 1 (2 cycles) -> Lane 3 sends USB ACK!
;        - PID == 0x69 (IN):    fire EVTOUT 2 (2 cycles) -> Lane 3 sends USB DATA1 HID packet!
;        - PID == 0x2D (SETUP): no handshake (followed by DATA0 per USB 1.1 spec)
;   7. If TX triggered, wait for EVTOUT 4 from Lane 3 (TX complete & Hi-Z) before re-arming RX!
;
; Re-arming: a PID that needs no answer goes back to rx_idle 9 cycles after the EOP's SE0-to-J
; edge, so the next host packet may start after the USB minimum inter-packet delay of 2 bit
; times (66 cycles). The >= 2 bit-time wait before an answer is in the trig_* paths only.
; (It used to be one `WAITPIN_HI 1, 70` for every PID, which re-armed after 78 cycles and
; misread every packet sent 2 bit times after the previous one; docs/JITTER.md.)

.equ BIT_NOP 28             ; 1(INBIT)+1(NRZI_DEC)+1(SHRC)+(1+28)(NOP)+1(DJNZ) = 33 cyc/bit
.equ SYNC_K_WAIT 251        ; SOP edge -> SYNC bit 7 (K) sampled 252 cycles later, PID bit k at 285 + 33k
; The host's bit is 33.33 cycles and this loop's 33, so the samples drift 1/3 cycle per bit
; against a nominal host. 251 puts the PID samples between 2 cycles late (bit 0) and on centre
; (bit 7), so a host 1.5 % slow or fast (USB's tolerance) is at most 8 cycles off, leaving
; 8.7 of the 16.7-cycle half bit for edge jitter (tUJR1, 152 ns between transitions). With 247
; every sample was 4 cycles early and a slow host lost 4.8 % of packets at that jitter
; (docs/JITTER.md).

        ; One-time shared codec initialization: USB 1.1 CRC16 (0xA001) + NRZI + Bit-Stuffing
        LDI     r0, 0x01
        CODEC_POLY_LO r0
        LDI     r0, 0xA0
        CODEC_POLY_HI r0
        LDI     r0, 0x07            ; b0=CRC16, b1=NRZI, b2=Bit-Stuffing
        CODEC_MODE r0

rx_idle:
        WAITPIN_FALL 1, SYNC_K_WAIT ; detect J->K (D- falling edge), wait to center of SYNC bit 7 (K)
        INBIT   r3, 1, 0, 1, 0      ; peek D- (should be 0=K) into carry
        CODEC_NRZI_DEC              ; synchronize codec rxNrzi = 0 (K)
        NOP     29                  ; wait 30 cyc (+1 LDI +1 INBIT... = 33 cyc from SYNC bit 7 to PID bit 0)
        LDI     r1, 8               ; 8 PID bits (LSB-first)

pid_loop:
        INBIT   r3, 1, 0, 1, 0      ; (1) carry <- D- (J=1, K=0)
        CODEC_NRZI_DEC              ; (2) carry <- NRZI decoded data bit
        SHRC    r0                  ; (3) shift decoded bit into MSB of r0 (LSB-first)
        NOP     BIT_NOP             ; (4..23 = 20 cyc)
        DJNZ    r1, pid_loop        ; (33) -> exact 33 cycles/bit

        HOST_TX r0                  ; publish decoded USB PID to host readback

        ; Wait for End-Of-Packet SE0 (both D+ == 0 and D- == 0)
wait_se0:
        READ_PINS r2                ; r2[1:0] = {D-, D+}
        LDI     r3, 0x03
        AND     r2, r3
        JNZ     r2, wait_se0

        ; Wait for EOP end (bus returns to J idle: D- == 1)
        WAITPIN_HI 1, 0             ; J: end of EOP (the answer paths add the inter-packet delay)

        ; Check if PID == 0xC3 (DATA0) -> trigger ACK on Event channel 0 (mask 1)
        LDI     r3, 0xC3
        CMPEQ   r0, r3
        JC      trig_ack

        ; Check if PID == 0x69 (IN) -> trigger DATA1 HID packet on Event channel 1 (mask 2)
        LDI     r3, 0x69
        CMPEQ   r0, r3
        JC      trig_data1

        ; SETUP (0x2D) or other token: immediately re-arm for following DATA0
        JMP     rx_idle

trig_ack:
        NOP     69                  ; >= 2 bit times after J: EVTOUT on the same cycle as before
        EVTOUT  1                   ; wake Lane 3 WAITEVT
        EVTOUT  1                   ; hold 1 cycle so Lane 3 READEVT captures mask=1
        WAITEVT 0, 4                ; wait until Lane 3 finishes ACK + releases bus Hi-Z
        JMP     rx_idle

trig_data1:
        NOP     69                  ; >= 2 bit times after J: EVTOUT on the same cycle as before
        EVTOUT  2                   ; wake Lane 3 WAITEVT
        EVTOUT  2                   ; hold 1 cycle so Lane 3 READEVT captures mask=2
        WAITEVT 0, 4                ; wait until Lane 3 finishes DATA1 + releases bus Hi-Z
        JMP     rx_idle
