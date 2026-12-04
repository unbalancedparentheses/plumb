import Plumb.Timing.Certs.Can20Tx.Data

/-! Part 0 of 3 of the certificate of `can_20_tx.pasm`: chunks 0 .. 7; generated, do not edit. -/

namespace Plumb.Timing.Certs.Can20Tx

open Plumb.Timing Plumb.Firmware

theorem part0 : partOk (romOf words) spec (decodeC certData) 8 0 = true := by
  decide +kernel

end Plumb.Timing.Certs.Can20Tx
