import Plumb.Timing.Certs.Eth10basetTx.Data

/-! Part 22 of 26 of the certificate of `eth_10baset_tx.pasm`: chunks 176 .. 183; generated, do not edit. -/

namespace Plumb.Timing.Certs.Eth10basetTx

open Plumb.Timing Plumb.Firmware

theorem part22 : partOk (romOf words) spec (decodeC certData) 8 22 = true := by
  decide +kernel

end Plumb.Timing.Certs.Eth10basetTx
