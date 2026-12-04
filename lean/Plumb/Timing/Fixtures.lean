import Plumb.Spec.ISA

/-!
# Timing-checker fixtures (`Plumb.Timing.Fixtures`)

Programs that are not shipped firmware but that the timing checker's results are about. Each one
is the Lean twin of `firmware/timing/<name>.pasm`; `make verify-asm` assembles every `.pasm` in
`firmware/timing/` and checks it is word for word the program listed in `fixtures` (printed by
`lake exe plumb-timing fixtures`).
-/

namespace Plumb.Timing

open Plumb.Spec Plumb.Spec.Encode

/-- `firmware/timing/uart_rx_8word_old.pasm`: the receiver as shipped before the back-to-back fix
    (bit 7 sampled inside the loop, so the lane returns to `rx_idle` only at cycle 80). -/
def uartRx8 : List (BitVec 16) :=
  [ waitpin 3#2 0#2 10#8         -- 0 rx_idle: WAITPIN_FALL 0, 10
  , ldi 1#2 8#8                  -- 1          LDI r1, 8
  , inbit 0#2 0#2 6#6 0#1 0#1    -- 2 rx_loop: INBIT r0, 0, 6, 0, 0
  , djnz 1#2 2#6                 -- 3          DJNZ r1, rx_loop
  , hostio 0#2 0#2               -- 4          HOST_TX r0
  , evtout 1#4                   -- 5          EVTOUT 1
  , waitpin 1#2 0#2 0#8          -- 6          WAITPIN_HI 0, 0
  , jmp 0#2 0#2 0#6 ]            -- 7          JMP rx_idle

/-- Every fixture, by the stem of its `.pasm` file in `firmware/timing/`. -/
def fixtures : List (String × List (BitVec 16)) :=
  [ ("uart_rx_8word_old", uartRx8) ]

end Plumb.Timing
