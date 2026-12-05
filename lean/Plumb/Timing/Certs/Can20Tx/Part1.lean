import Plumb.Timing.Certs.Can20Tx.Data

/-! Part 1 of 3 of the certificate of `can_20_tx.pasm`: chunks 8 .. 15; generated, do not edit. -/

namespace Plumb.Timing.Certs.Can20Tx

open Plumb.Timing Plumb.Firmware

theorem part1 : partOk (romOf words) spec (decodeC certData) 8 1 = true := by
  decide +kernel

end Plumb.Timing.Certs.Can20Tx
