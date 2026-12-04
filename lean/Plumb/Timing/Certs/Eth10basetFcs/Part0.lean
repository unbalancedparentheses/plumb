import Plumb.Timing.Certs.Eth10basetFcs.Data

/-! Part 0 of 2 of the certificate of `eth_10baset_fcs.pasm`: chunks 0 .. 7; generated, do not edit. -/

namespace Plumb.Timing.Certs.Eth10basetFcs

open Plumb.Timing Plumb.Firmware

theorem part0 : partOk (romOf words) spec (decodeC certData) 8 0 = true := by
  decide +kernel

end Plumb.Timing.Certs.Eth10basetFcs
