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

/-- `firmware/programs/i2c_master.pasm`: open-drain I2C byte write. Pin 0 SDA, pin 1 SCL, driven
    only through output enable (`outOe = 1` pulls low). Loop head `i2c_wait` is word 2. -/
def i2cMaster : List (BitVec 16) :=
  [ setpin 0#4 3#4               --  0           SETPIN 0x0, 0x3
  , setoe 0#4 3#4                --  1           SETOE 0x0, 0x3    ; release both
  , hostio 1#2 0#2               --  2 i2c_wait: HOST_RX r0
  , jmp 3#2 0#2 5#6              --  3           JC i2c_go
  , jmp 0#2 0#2 2#6              --  4           JMP i2c_wait
  , alu AluSub.NOT 0#2 0#2       --  5 i2c_go:   NOT r0
  , ldi 1#2 8#8                  --  6           LDI r1, 8
  , setoe 1#4 1#4                --  7           SETOE 0x1, 0x1    ; SDA low (START)
  , nop 2#8                      --  8           DELAY 2
  , setoe 2#4 2#4                --  9           SETOE 0x2, 0x2    ; SCL low
  , nop 2#8                      -- 10           DELAY 2
  , outbit 0#2 0#2 1#6 1#1 1#1   -- 11 i2c_bit:  OUTBIT r0, 0, 1, 1, 1 ; SDA from inverted MSB
  , setoe 0#4 2#4                -- 12           SETOE 0x0, 0x2    ; release SCL
  , nop 3#8                      -- 13           DELAY 3
  , setoe 2#4 2#4                -- 14           SETOE 0x2, 0x2    ; SCL low
  , djnz 1#2 11#6                -- 15           DJNZ r1, i2c_bit
  , setoe 0#4 1#4                -- 16           SETOE 0x0, 0x1    ; release SDA
  , nop 1#8                      -- 17           DELAY 1
  , setoe 0#4 2#4                -- 18           SETOE 0x0, 0x2    ; release SCL
  , nop 1#8                      -- 19           DELAY 1
  , ldi 2#2 0#8                  -- 20           LDI r2, 0
  , inbit 2#2 0#2 0#6 0#1 1#1    -- 21           INBIT r2, 0, 0, 0, 1 ; sample ACK
  , setoe 2#4 2#4                -- 22           SETOE 0x2, 0x2    ; SCL low
  , setoe 1#4 1#4                -- 23           SETOE 0x1, 0x1    ; SDA low
  , nop 1#8                      -- 24           DELAY 1
  , setoe 0#4 2#4                -- 25           SETOE 0x0, 0x2    ; SCL high
  , nop 2#8                      -- 26           DELAY 2
  , setoe 0#4 1#4                -- 27           SETOE 0x0, 0x1    ; SDA high (STOP)
  , hostio 0#2 2#2               -- 28           HOST_TX r2
  , jmp 0#2 0#2 2#6 ]            -- 29           JMP i2c_wait

/-- `firmware/programs/ws2812_tx.pasm`: WS2812B transmitter on pin 0, 16 cycles per bit (high
    for 5 cycles for a 0, 11 cycles for a 1), MSB first. Loop head `ws_wait` is word 2. -/
def ws2812Tx : List (BitVec 16) :=
  [ setoe 1#4 1#4                --  0          SETOE 0x1, 0x1
  , setpin 0#4 1#4               --  1          SETPIN 0x0, 0x1   ; idle low
  , hostio 1#2 0#2               --  2 ws_wait: HOST_RX r0
  , jmp 3#2 0#2 5#6              --  3          JC ws_send
  , jmp 0#2 0#2 2#6              --  4          JMP ws_wait
  , ldi 1#2 8#8                  --  5 ws_send: LDI r1, 8
  , setpin 1#4 1#4               --  6 ws_bit:  SETPIN 0x1, 0x1   ; rising edge
  , alu AluSub.SHL 0#2 0#2       --  7          SHL r0            ; carry <- MSB
  , jmp 3#2 0#2 14#6             --  8          JC ws_one
  , nop 1#8                      --  9          NOP 1
  , setpin 0#4 1#4               -- 10          SETPIN 0x0, 0x1   ; falling edge (bit 0)
  , nop 8#8                      -- 11          NOP 8
  , djnz 1#2 6#6                 -- 12          DJNZ r1, ws_bit
  , jmp 0#2 0#2 2#6              -- 13          JMP ws_wait
  , nop 7#8                      -- 14 ws_one:  NOP 7
  , setpin 0#4 1#4               -- 15          SETPIN 0x0, 0x1   ; falling edge (bit 1)
  , nop 2#8                      -- 16          NOP 2
  , djnz 1#2 6#6                 -- 17          DJNZ r1, ws_bit
  , jmp 0#2 0#2 2#6 ]            -- 18          JMP ws_wait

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

/-- Every shipped program, by file name, for `plumb-firmware`. -/
def shipped : List (String × List (BitVec 16)) :=
  [ ("uart_tx", uartTx), ("uart_rx", uartRx), ("spi_master", spiMaster)
  , ("i2c_master", i2cMaster), ("ws2812_tx", ws2812Tx), ("swd_host", swdHost) ]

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

theorem i2cMaster_words : i2cMaster =
    [0x4003#16, 0x5003#16, 0xF100#16, 0x9C05#16, 0x9002#16, 0x200C#16, 0x1408#16, 0x5011#16,
     0x0002#16, 0x5022#16, 0x0002#16, 0x6007#16, 0x5002#16, 0x0003#16, 0x5022#16, 0xA40B#16,
     0x5001#16, 0x0001#16, 0x5002#16, 0x0001#16, 0x1800#16, 0x7801#16, 0x5022#16, 0x5011#16,
     0x0001#16, 0x5002#16, 0x0002#16, 0x5001#16, 0xF800#16, 0x9002#16] := by decide

theorem ws2812Tx_words : ws2812Tx =
    [0x5011#16, 0x4001#16, 0xF100#16, 0x9C05#16, 0x9002#16, 0x1408#16, 0x4011#16, 0x2008#16,
     0x9C0E#16, 0x0001#16, 0x4001#16, 0x0008#16, 0xA406#16, 0x9002#16, 0x0007#16, 0x4001#16,
     0x0002#16, 0xA406#16, 0x9002#16] := by decide

theorem swdHost_words : swdHost =
    [0x4013#16, 0x5033#16, 0xF900#16, 0x9C05#16, 0x9002#16, 0x2E00#16, 0x9608#16, 0x1801#16,
     0xF100#16, 0x9C0B#16, 0x9008#16, 0x1408#16, 0x6004#16, 0x4022#16, 0x0003#16, 0x4002#16,
     0xA40C#16, 0xA808#16, 0x9702#16, 0x5001#16, 0x0001#16, 0x4022#16, 0x0003#16, 0x4002#16,
     0x1403#16, 0x7004#16, 0x4022#16, 0x0003#16, 0x4002#16, 0xA419#16, 0xF000#16, 0x1420#16,
     0x210D#16, 0x9C29#16, 0x0001#16, 0x4022#16, 0x0003#16, 0x4013#16, 0x5011#16, 0xF000#16,
     0x9002#16, 0x1804#16, 0xFD00#16, 0x9C2D#16, 0x902A#16, 0x1408#16, 0x7004#16, 0x4022#16,
     0x0003#16, 0x4002#16, 0xA42E#16, 0xF000#16, 0xA82A#16, 0xFD00#16, 0x9C38#16, 0x9035#16,
     0x1000#16, 0x7004#16, 0x4022#16, 0x0003#16, 0x4002#16, 0x9022#16] := by decide

end Plumb.Firmware
