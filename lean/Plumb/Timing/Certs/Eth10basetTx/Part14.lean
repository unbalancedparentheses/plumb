import Plumb.Timing.Certs.Eth10basetTx.Data

/-! Part 14 of 26 of the certificate of `eth_10baset_tx.pasm`: chunks 112 .. 119; generated, do not edit. -/

namespace Plumb.Timing.Certs.Eth10basetTx

open Plumb.Timing Plumb.Firmware

theorem part14 : partOk (romOf words) spec (decodeC certData) 8 14 = true := by
  decide +kernel

end Plumb.Timing.Certs.Eth10basetTx
