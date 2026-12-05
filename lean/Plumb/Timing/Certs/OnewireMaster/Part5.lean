import Plumb.Timing.Certs.OnewireMaster.Data

/-! Part 5 of 9 of the certificate of `onewire_master.pasm`: chunks 40 .. 47; generated, do not edit. -/

namespace Plumb.Timing.Certs.OnewireMaster

open Plumb.Timing Plumb.Firmware

theorem part5 : partOk (romOf words) spec (decodeC certData) 8 5 = true := by
  decide +kernel

end Plumb.Timing.Certs.OnewireMaster
