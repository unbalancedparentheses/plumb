import Plumb.Timing.Certs.Eth10basetStreamFcs.Data

/-! Part 1 of 2 of the certificate of `eth_10baset_stream_fcs.pasm`: chunks 8 .. 15; generated, do not edit. -/

namespace Plumb.Timing.Certs.Eth10basetStreamFcs

open Plumb.Timing Plumb.Firmware

theorem part1 : partOk (romOf words) spec (decodeC certData) 8 1 = true := by
  decide +kernel

end Plumb.Timing.Certs.Eth10basetStreamFcs
