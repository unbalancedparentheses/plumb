import Plumb.Timing.Certs.OnewireMaster.Data

/-! Part 3 of 9 of the certificate of `onewire_master.pasm`: chunks 24 .. 31; generated, do not edit. -/

namespace Plumb.Timing.Certs.OnewireMaster

open Plumb.Timing Plumb.Firmware

theorem part3 : partOk (romOf words) spec (decodeC certData) 8 3 = true := by
  decide +kernel

end Plumb.Timing.Certs.OnewireMaster
