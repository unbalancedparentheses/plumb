import Plumb.Timing.Certs.Can20Tx.Data

/-! Part 2 of 3 of the certificate of `can_20_tx.pasm`: chunks 16 .. 23; generated, do not edit. -/

namespace Plumb.Timing.Certs.Can20Tx

open Plumb.Timing Plumb.Firmware

theorem part2 : partOk (romOf words) spec (decodeC certData) 8 2 = true := by
  decide +kernel

end Plumb.Timing.Certs.Can20Tx
