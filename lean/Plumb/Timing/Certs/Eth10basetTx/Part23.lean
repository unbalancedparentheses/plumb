import Plumb.Timing.Certs.Eth10basetTx.Data

/-! Part 23 of 26 of the certificate of `eth_10baset_tx.pasm`: chunks 184 .. 191; generated, do not edit. -/

namespace Plumb.Timing.Certs.Eth10basetTx

open Plumb.Timing Plumb.Firmware

theorem part23 : partOk (romOf words) spec (decodeC certData) 8 23 = true := by
  decide +kernel

end Plumb.Timing.Certs.Eth10basetTx
