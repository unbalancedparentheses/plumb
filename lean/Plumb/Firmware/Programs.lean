import Plumb.Spec.ISA

/-!
# Shipped firmware, as Lean values (`Plumb.Firmware.Programs`)

These lists are the source of truth for the programs in `firmware/programs/`. Each entry is
one instruction of the matching `.pasm` file, in order. `make verify-asm` assembles the `.pasm`
files and checks they produce exactly these words (`plumb-firmware` prints them), so the
programs proved in `Plumb.Proofs.ShippedFirmware` are the programs that ship.

The `*_words` lemmas restate each program as literal machine words; the proofs use them so that
symbolic execution does not have to unfold the encoders.
-/

namespace Plumb.Firmware

open Plumb.Spec Plumb.Spec.Encode

/-- Instruction memory contents for a program: word `pc`, or `0` (a `NOP`) past the end. -/
def romOf (p : List (BitVec 16)) (pc : BitVec 6) : BitVec 16 := p.getD pc.toNat 0#16

/-- `firmware/programs/uart_tx.pasm`: 8N1 transmitter on pin 0, 8 cycles per bit, byte taken
    from the host FIFO. Loop head `wait_byte` is word 3. -/
def uartTx : List (BitVec 16) :=
  [ setpin 1#4 1#4           --  0        SETPIN  1, 1      ; idle high, before enabling
  , setoe 1#4 1#4            --  1        SETOE   1, 1
  , nop 3#8                  --  2        DELAY   3
  , hostio 1#2 0#2           --  3 wait_byte: HOST_RX r0   ; carry = valid
  , jmp 3#2 0#2 6#6          --  4        JC      send_frame
  , jmp 0#2 0#2 3#6          --  5        JMP     wait_byte
  , ldi 1#2 8#8              --  6 send_frame: LDI r1, 8
  , setpin 0#4 1#4           --  7        SETPIN  0, 1      ; START
  , nop 6#8                  --  8        DELAY   6
  , outbit 0#2 0#2 6#6 0#1 0#1 -- 9 tx_loop: OUTBIT r0, 0, 6, 0, 0
  , djnz 1#2 9#6             -- 10        DJNZ    r1, tx_loop
  , setpin 1#4 1#4           -- 11        SETPIN  1, 1      ; STOP
  , nop 7#8                  -- 12        DELAY   7
  , jmp 0#2 0#2 3#6 ]        -- 13        JMP     wait_byte

/-- `firmware/programs/uart_rx.pasm`: 8N1 receiver on pin 0, samples at bit centres (8 cycles
    per bit), publishes the byte with `HOST_TX` and pulses event 1. Bit 7 is sampled outside the
    loop with no trailing delay, so the receiver is back at its loop head (word 0) early in the
    STOP bit and catches a following frame even from a fast transmitter. -/
def uartRx : List (BitVec 16) :=
  [ waitpin 3#2 0#2 10#8         -- 0 rx_idle: WAITPIN_FALL 0, 10
  , ldi 1#2 7#8                  -- 1          LDI r1, 7
  , inbit 0#2 0#2 6#6 0#1 0#1    -- 2 rx_loop: INBIT r0, 0, 6, 0, 0
  , djnz 1#2 2#6                 -- 3          DJNZ r1, rx_loop
  , inbit 0#2 0#2 0#6 0#1 0#1    -- 4          INBIT r0, 0, 0, 0, 0
  , hostio 0#2 0#2               -- 5          HOST_TX r0
  , evtout 1#4                   -- 6          EVTOUT 1
  , waitpin 1#2 0#2 0#8          -- 7          WAITPIN_HI 0, 0
  , jmp 0#2 0#2 0#6 ]            -- 8          JMP rx_idle

/-- `firmware/programs/spi_master.pasm`: SPI mode 0 master. Pin 0 MOSI, pin 1 SCLK, pin 2 CS_n;
    input pin 0 MISO. Loop head `spi_wait` is word 2. -/
def spiMaster : List (BitVec 16) :=
  [ setpin 4#4 7#4               -- 0           SETPIN 0x4, 0x7   ; CS_n=1, SCLK=0, before enabling
  , setoe 7#4 7#4                -- 1           SETOE 0x7, 0x7
  , hostio 1#2 0#2               -- 2 spi_wait: HOST_RX r0
  , jmp 3#2 0#2 5#6              -- 3           JC spi_xfer
  , jmp 0#2 0#2 2#6              -- 4           JMP spi_wait
  , ldi 1#2 8#8                  -- 5 spi_xfer: LDI r1, 8
  , ldi 3#2 0#8                  -- 6           LDI r3, 0
  , setpin 0#4 4#4               -- 7           SETPIN 0x0, 0x4   ; CS_n = 0
  , outbit 0#2 0#2 0#6 0#1 1#1   -- 8 spi_loop: OUTBIT r0, 0, 0, 0, 1 ; MOSI = MSB
  , setpin 2#4 2#4               -- 9           SETPIN 0x2, 0x2   ; SCLK = 1
  , inbit 3#2 0#2 0#6 0#1 1#1    -- 10          INBIT r3, 0, 0, 0, 1 ; sample MISO
  , setpin 0#4 2#4               -- 11          SETPIN 0x0, 0x2   ; SCLK = 0
  , djnz 1#2 8#6                 -- 12          DJNZ r1, spi_loop
  , setpin 4#4 4#4               -- 13          SETPIN 0x4, 0x4   ; CS_n = 1
  , hostio 0#2 3#2               -- 14          HOST_TX r3
  , jmp 0#2 0#2 2#6 ]            -- 15          JMP spi_wait

/-- `firmware/programs/i2c_master.pasm` with SCL rate parameter `lo`, `hi` (words 2 and 3, loaded
    into `r2` and `r3` at boot): open-drain I2C byte write. Pin 0 SDA, pin 1 SCL, driven only
    through output enable (`outOe = 1` pulls low). SCL is low for `lo + 20` cycles and high for
    `hi + 2` per bit. Loop head `i2c_wait` is word 4. -/
def i2cMasterAt (lo hi : BitVec 8) : List (BitVec 16) :=
  [ setpin 0#4 3#4               --  0           SETPIN 0x0, 0x3
  , setoe 0#4 3#4                --  1           SETOE 0x0, 0x3    ; release both
  , ldi 2#2 lo                   --  2           LDI r2, lo        ; SCL low wait
  , ldi 3#2 hi                   --  3           LDI r3, hi        ; SCL high wait
  , hostio 1#2 0#2               --  4 i2c_wait: HOST_RX r0
  , jmp 3#2 0#2 7#6              --  5           JC i2c_go
  , jmp 0#2 0#2 4#6              --  6           JMP i2c_wait
  , alu AluSub.NOT 0#2 0#2       --  7 i2c_go:   NOT r0
  , ldi 1#2 8#8                  --  8           LDI r1, 8
  , setoe 1#4 1#4                --  9           SETOE 0x1, 0x1    ; SDA low (START)
  , waitr 3#2                    -- 10           WAITR r3
  , setoe 2#4 2#4                -- 11           SETOE 0x2, 0x2    ; SCL low
  , nop 15#8                     -- 12 i2c_bit:  NOP 15            ; data hold
  , outbit 0#2 0#2 0#6 1#1 1#1   -- 13           OUTBIT r0, 0, 0, 1, 1 ; SDA from inverted MSB
  , waitr 2#2                    -- 14           WAITR r2
  , setoe 0#4 2#4                -- 15           SETOE 0x0, 0x2    ; release SCL
  , waitr 3#2                    -- 16           WAITR r3
  , setoe 2#4 2#4                -- 17           SETOE 0x2, 0x2    ; SCL low
  , djnz 1#2 12#6                -- 18           DJNZ r1, i2c_bit
  , nop 15#8                     -- 19           NOP 15
  , setoe 0#4 1#4                -- 20           SETOE 0x0, 0x1    ; release SDA
  , waitr 2#2                    -- 21           WAITR r2
  , setoe 0#4 2#4                -- 22           SETOE 0x0, 0x2    ; release SCL (ACK clock)
  , waitr 3#2                    -- 23           WAITR r3
  , inbit 0#2 0#2 0#6 0#1 1#1    -- 24           INBIT r0, 0, 0, 0, 1 ; sample ACK
  , setoe 2#4 2#4                -- 25           SETOE 0x2, 0x2    ; SCL low
  , nop 15#8                     -- 26           NOP 15
  , setoe 1#4 1#4                -- 27           SETOE 0x1, 0x1    ; SDA low
  , waitr 2#2                    -- 28           WAITR r2
  , setoe 0#4 2#4                -- 29           SETOE 0x0, 0x2    ; SCL high
  , waitr 3#2                    -- 30           WAITR r3
  , setoe 0#4 1#4                -- 31           SETOE 0x0, 0x1    ; SDA high (STOP)
  , waitr 2#2                    -- 32           WAITR r2          ; bus free time
  , hostio 0#2 0#2               -- 33           HOST_TX r0
  , jmp 0#2 0#2 4#6 ]            -- 34           JMP i2c_wait

/-- The shipped `i2c_master.pasm`: standard mode, 100 kHz (`lo = 235`, `hi = 243`: SCL low
    255 cycles, high 245, period 500 cycles at 50 MHz). -/
def i2cMaster : List (BitVec 16) := i2cMasterAt 235#8 243#8

/-- `firmware/programs/ws2812_tx.pasm`: WS2812B transmitter on pin 0, 62-cycle bit cells
    (1.24 us at 50 MHz), high for 20 cycles for a 0 and 40 cycles for a 1, MSB first. Bytes
    follow each other without a gap while the host FIFO has one at the end of a byte; otherwise
    the line is held low for the latch (reset) time. Loop head `ws_wait` is word 2. -/
def ws2812Tx : List (BitVec 16) :=
  [ setoe 1#4 1#4                --  0          SETOE 0x1, 0x1
  , setpin 0#4 1#4               --  1          SETPIN 0x0, 0x1   ; idle low
  , hostio 1#2 0#2               --  2 ws_wait: HOST_RX r0
  , jmp 3#2 0#2 5#6              --  3          JC ws_send
  , jmp 0#2 0#2 2#6              --  4          JMP ws_wait
  , ldi 1#2 8#8                  --  5 ws_send: LDI r1, 8
  , setpin 1#4 1#4               --  6 ws_bit:  SETPIN 0x1, 0x1   ; rising edge
  , alu AluSub.SHL 0#2 0#2       --  7          SHL r0            ; carry <- MSB
  , jmp 3#2 0#2 13#6             --  8          JC ws_one
  , nop 16#8                     --  9          NOP 16
  , setpin 0#4 1#4               -- 10          SETPIN 0x0, 0x1   ; falling edge (bit 0)
  , nop 18#8                     -- 11          NOP 18
  , jmp 0#2 0#2 15#6             -- 12          JMP ws_low
  , nop 36#8                     -- 13 ws_one:  NOP 36
  , setpin 0#4 1#4               -- 14          SETPIN 0x0, 0x1   ; falling edge (bit 1)
  , djnz 1#2 25#6                -- 15 ws_low:  DJNZ r1, ws_more
  , hostio 1#2 0#2               -- 16          HOST_RX r0        ; next byte?
  , jmp 3#2 0#2 22#6             -- 17          JC ws_next
  , ldi 2#2 60#8                 -- 18          LDI r2, 60        ; end of frame: latch
  , nop 249#8                    -- 19 ws_rst:  NOP 249
  , djnz 2#2 19#6                -- 20          DJNZ r2, ws_rst
  , jmp 0#2 0#2 2#6              -- 21          JMP ws_wait
  , ldi 1#2 8#8                  -- 22 ws_next: LDI r1, 8
  , nop 15#8                     -- 23          NOP 15
  , jmp 0#2 0#2 6#6              -- 24          JMP ws_bit
  , nop 18#8                     -- 25 ws_more: NOP 18
  , jmp 0#2 0#2 6#6 ]            -- 26          JMP ws_bit

/-- `firmware/programs/swd_host.pasm`: ARM Serial Wire Debug host. Pin 0 SWDIO (output, output
    enable and input), pin 1 SWCLK; 9-cycle bit cells. Commands from the host FIFO: `n > 0` then
    `n` bytes clocked out LSB first, or `0` then a request byte for a read transaction (request,
    turnaround, ACK, and if the ACK is OK four token-paced data bytes and parity, turnaround).
    Loop head `cmd` is word 2. -/
def swdHost : List (BitVec 16) :=
  [ setpin 1#4 3#4               --  0           SETPIN 0x1, 0x3   ; SWDIO=1, SWCLK=0
  , setoe 3#4 3#4                --  1           SETOE 0x3, 0x3
  , hostio 1#2 2#2               --  2 cmd:      HOST_RX r2
  , jmp 3#2 0#2 5#6              --  3           JC have
  , jmp 0#2 0#2 2#6              --  4           JMP cmd
  , alu AluSub.MOV 3#2 2#2       --  5 have:     MOV r3, r2
  , jmp 1#2 2#2 8#6              --  6           JNZ r2, bytes
  , ldi 2#2 1#8                  --  7           LDI r2, 1
  , hostio 1#2 0#2               --  8 bytes:    HOST_RX r0
  , jmp 3#2 0#2 11#6             --  9           JC gotb
  , jmp 0#2 0#2 8#6              -- 10           JMP bytes
  , ldi 1#2 8#8                  -- 11 gotb:     LDI r1, 8
  , outbit 0#2 0#2 1#6 0#1 0#1   -- 12 wbit:     OUTBIT r0, 0, 1, 0, 0
  , setpin 2#4 2#4               -- 13           SETPIN 0x2, 0x2   ; SWCLK rising
  , nop 3#8                      -- 14           DELAY 3
  , setpin 0#4 2#4               -- 15           SETPIN 0x0, 0x2   ; SWCLK falling
  , djnz 1#2 12#6                -- 16           DJNZ r1, wbit
  , djnz 2#2 8#6                 -- 17           DJNZ r2, bytes
  , jmp 1#2 3#2 2#6              -- 18           JNZ r3, cmd
  , setoe 0#4 1#4                -- 19           SETOE 0x0, 0x1    ; release SWDIO
  , nop 1#8                      -- 20           DELAY 1
  , setpin 2#4 2#4               -- 21           SETPIN 0x2, 0x2   ; turnaround clock
  , nop 3#8                      -- 22           DELAY 3
  , setpin 0#4 2#4               -- 23           SETPIN 0x0, 0x2
  , ldi 1#2 3#8                  -- 24           LDI r1, 3
  , inbit 0#2 0#2 1#6 0#1 0#1    -- 25 ack:      INBIT r0, 0, 1, 0, 0
  , setpin 2#4 2#4               -- 26           SETPIN 0x2, 0x2
  , nop 3#8                      -- 27           DELAY 3
  , setpin 0#4 2#4               -- 28           SETPIN 0x0, 0x2
  , djnz 1#2 25#6                -- 29           DJNZ r1, ack
  , hostio 0#2 0#2               -- 30           HOST_TX r0        ; ACK << 5
  , ldi 1#2 0x20#8               -- 31           LDI r1, 0x20
  , alu AluSub.CMPEQ 0#2 1#2     -- 32           CMPEQ r0, r1
  , jmp 3#2 0#2 41#6             -- 33           JC ok
  , nop 1#8                      -- 34 tail:     DELAY 1
  , setpin 2#4 2#4               -- 35           SETPIN 0x2, 0x2   ; turnaround clock
  , nop 3#8                      -- 36           DELAY 3
  , setpin 1#4 3#4               -- 37           SETPIN 0x1, 0x3   ; SWCLK low, SWDIO=1
  , setoe 1#4 1#4                -- 38           SETOE 0x1, 0x1    ; drive SWDIO again
  , hostio 0#2 0#2               -- 39           HOST_TX r0
  , jmp 0#2 0#2 2#6              -- 40           JMP cmd
  , ldi 2#2 4#8                  -- 41 ok:       LDI r2, 4
  , hostio 1#2 3#2               -- 42 dbyte:    HOST_RX r3        ; token
  , jmp 3#2 0#2 45#6             -- 43           JC dgo
  , jmp 0#2 0#2 42#6             -- 44           JMP dbyte
  , ldi 1#2 8#8                  -- 45 dgo:      LDI r1, 8
  , inbit 0#2 0#2 1#6 0#1 0#1    -- 46 dbit:     INBIT r0, 0, 1, 0, 0
  , setpin 2#4 2#4               -- 47           SETPIN 0x2, 0x2
  , nop 3#8                      -- 48           DELAY 3
  , setpin 0#4 2#4               -- 49           SETPIN 0x0, 0x2
  , djnz 1#2 46#6                -- 50           DJNZ r1, dbit
  , hostio 0#2 0#2               -- 51           HOST_TX r0        ; data byte
  , djnz 2#2 42#6                -- 52           DJNZ r2, dbyte
  , hostio 1#2 3#2               -- 53 ptok:     HOST_RX r3        ; token
  , jmp 3#2 0#2 56#6             -- 54           JC par
  , jmp 0#2 0#2 53#6             -- 55           JMP ptok
  , ldi 0#2 0#8                  -- 56 par:      LDI r0, 0
  , inbit 0#2 0#2 1#6 0#1 0#1    -- 57           INBIT r0, 0, 1, 0, 0 ; parity
  , setpin 2#4 2#4               -- 58           SETPIN 0x2, 0x2
  , nop 3#8                      -- 59           DELAY 3
  , setpin 0#4 2#4               -- 60           SETPIN 0x0, 0x2
  , jmp 0#2 0#2 34#6 ]           -- 61           JMP tail

/-- `firmware/programs/eth_10m_serializer_tx.pasm`: feeds the 10BASE-T serializer one byte per
    `HOST_TX` on lane 0: byte 0 on cycle 3, byte 1 340 cycles later, then one byte every 40
    cycles (60 bytes: broadcast destination, source `02:50:4C:55:4D:42`, EtherType `0x88B5`,
    payload `00 .. 2D`), then parks at `done` (word 38). -/
def eth10mSerializerTx : List (BitVec 16) :=
  [ ldi 0#2 0xFF#8               --  0       LDI r0, 0xFF
  , ldi 2#2 5#8                  --  1       LDI r2, 5
  , ldi 1#2 0#8                  --  2       LDI r1, 0
  , hostio 0#2 0#2               --  3       HOST_TX r0
  , nop 255#8                    --  4       NOP 255
  , nop 82#8                     --  5       NOP 82
  , hostio 0#2 0#2               --  6 dst:  HOST_TX r0
  , nop 37#8                     --  7       NOP 37
  , djnz 2#2 6#6                 --  8       DJNZ r2, dst
  , ldi 0#2 0x02#8               --  9       LDI r0, 0x02
  , hostio 0#2 0#2               -- 10       HOST_TX r0
  , nop 37#8                     -- 11       NOP 37
  , ldi 0#2 0x50#8               -- 12       LDI r0, 0x50
  , hostio 0#2 0#2               -- 13       HOST_TX r0
  , nop 37#8                     -- 14       NOP 37
  , ldi 0#2 0x4C#8               -- 15       LDI r0, 0x4C
  , hostio 0#2 0#2               -- 16       HOST_TX r0
  , nop 37#8                     -- 17       NOP 37
  , ldi 0#2 0x55#8               -- 18       LDI r0, 0x55
  , hostio 0#2 0#2               -- 19       HOST_TX r0
  , nop 37#8                     -- 20       NOP 37
  , ldi 0#2 0x4D#8               -- 21       LDI r0, 0x4D
  , hostio 0#2 0#2               -- 22       HOST_TX r0
  , nop 37#8                     -- 23       NOP 37
  , ldi 0#2 0x42#8               -- 24       LDI r0, 0x42
  , hostio 0#2 0#2               -- 25       HOST_TX r0
  , nop 37#8                     -- 26       NOP 37
  , ldi 0#2 0x88#8               -- 27       LDI r0, 0x88
  , hostio 0#2 0#2               -- 28       HOST_TX r0
  , nop 37#8                     -- 29       NOP 37
  , ldi 0#2 0xB5#8               -- 30       LDI r0, 0xB5
  , hostio 0#2 0#2               -- 31       HOST_TX r0
  , ldi 2#2 46#8                 -- 32       LDI r2, 46
  , nop 37#8                     -- 33       NOP 37
  , hostio 0#2 1#2               -- 34 pay:  HOST_TX r1
  , alu AluSub.INC 1#2 0#2       -- 35       INC r1
  , nop 36#8                     -- 36       NOP 36
  , djnz 2#2 34#6                -- 37       DJNZ r2, pay
  , jmp 0#2 0#2 38#6 ]           -- 38 done: JMP done

/-- Every shipped program, by file name, for `plumb-firmware`. -/
def shipped : List (String × List (BitVec 16)) :=
  [ ("uart_tx", uartTx), ("uart_rx", uartRx), ("spi_master", spiMaster)
  , ("i2c_master", i2cMaster), ("ws2812_tx", ws2812Tx), ("swd_host", swdHost)
  , ("eth_10m_serializer_tx", eth10mSerializerTx) ]

theorem uartTx_words : uartTx =
    [0x4011#16, 0x5011#16, 0x0003#16, 0xF100#16, 0x9C06#16, 0x9003#16, 0x1408#16, 0x4001#16,
     0x0006#16, 0x6018#16, 0xA409#16, 0x4011#16, 0x0007#16, 0x9003#16] := by decide

theorem uartRx_words : uartRx =
    [0x8C0A#16, 0x1407#16, 0x7018#16, 0xA402#16, 0x7000#16, 0xF000#16, 0xC001#16, 0x8400#16,
     0x9000#16] := by
  decide

theorem spiMaster_words : spiMaster =
    [0x4047#16, 0x5077#16, 0xF100#16, 0x9C05#16, 0x9002#16, 0x1408#16, 0x1C00#16, 0x4004#16,
     0x6001#16, 0x4022#16, 0x7C01#16, 0x4002#16, 0xA408#16, 0x4044#16, 0xFC00#16, 0x9002#16] := by
  decide

theorem i2cMasterAt_words (lo hi : BitVec 8) : i2cMasterAt lo hi =
    [0x4003#16, 0x5003#16, ldi 2#2 lo, ldi 3#2 hi, 0xF100#16, 0x9C07#16, 0x9004#16, 0x200C#16,
     0x1408#16, 0x5011#16, 0xBC00#16, 0x5022#16, 0x000F#16, 0x6003#16, 0xB800#16, 0x5002#16,
     0xBC00#16, 0x5022#16, 0xA40C#16, 0x000F#16, 0x5001#16, 0xB800#16, 0x5002#16, 0xBC00#16,
     0x7001#16, 0x5022#16, 0x000F#16, 0x5011#16, 0xB800#16, 0x5002#16, 0xBC00#16, 0x5001#16,
     0xB800#16, 0xF000#16, 0x9004#16] := by
  simp only [i2cMasterAt, List.cons.injEq]; decide

theorem ws2812Tx_words : ws2812Tx =
    [0x5011#16, 0x4001#16, 0xF100#16, 0x9C05#16, 0x9002#16, 0x1408#16, 0x4011#16, 0x2008#16,
     0x9C0D#16, 0x0010#16, 0x4001#16, 0x0012#16, 0x900F#16, 0x0024#16, 0x4001#16, 0xA419#16,
     0xF100#16, 0x9C16#16, 0x183C#16, 0x00F9#16, 0xA813#16, 0x9002#16, 0x1408#16, 0x000F#16,
     0x9006#16, 0x0012#16, 0x9006#16] := by decide

theorem swdHost_words : swdHost =
    [0x4013#16, 0x5033#16, 0xF900#16, 0x9C05#16, 0x9002#16, 0x2E00#16, 0x9608#16, 0x1801#16,
     0xF100#16, 0x9C0B#16, 0x9008#16, 0x1408#16, 0x6004#16, 0x4022#16, 0x0003#16, 0x4002#16,
     0xA40C#16, 0xA808#16, 0x9702#16, 0x5001#16, 0x0001#16, 0x4022#16, 0x0003#16, 0x4002#16,
     0x1403#16, 0x7004#16, 0x4022#16, 0x0003#16, 0x4002#16, 0xA419#16, 0xF000#16, 0x1420#16,
     0x210D#16, 0x9C29#16, 0x0001#16, 0x4022#16, 0x0003#16, 0x4013#16, 0x5011#16, 0xF000#16,
     0x9002#16, 0x1804#16, 0xFD00#16, 0x9C2D#16, 0x902A#16, 0x1408#16, 0x7004#16, 0x4022#16,
     0x0003#16, 0x4002#16, 0xA42E#16, 0xF000#16, 0xA82A#16, 0xFD00#16, 0x9C38#16, 0x9035#16,
     0x1000#16, 0x7004#16, 0x4022#16, 0x0003#16, 0x4002#16, 0x9022#16] := by decide

theorem eth10mSerializerTx_words : eth10mSerializerTx =
    [0x10FF#16, 0x1805#16, 0x1400#16, 0xF000#16, 0x00FF#16, 0x0052#16, 0xF000#16, 0x0025#16,
     0xA806#16, 0x1002#16, 0xF000#16, 0x0025#16, 0x1050#16, 0xF000#16, 0x0025#16, 0x104C#16,
     0xF000#16, 0x0025#16, 0x1055#16, 0xF000#16, 0x0025#16, 0x104D#16, 0xF000#16, 0x0025#16,
     0x1042#16, 0xF000#16, 0x0025#16, 0x1088#16, 0xF000#16, 0x0025#16, 0x10B5#16, 0xF000#16,
     0x182E#16, 0x0025#16, 0xF400#16, 0x2406#16, 0x0024#16, 0xA822#16, 0x9026#16] := by decide

end Plumb.Firmware
