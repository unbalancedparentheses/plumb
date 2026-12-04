import Plumb.Timing.Certs.OnewireMaster.Data

/-! Part 7 of 9 of the certificate of `onewire_master.pasm`: chunks 56 .. 63; generated, do not edit. -/

namespace Plumb.Timing.Certs.OnewireMaster

open Plumb.Timing Plumb.Firmware

theorem part7 : partOk (romOf words) spec (decodeC certData) 8 7 = true := by
  decide +kernel

end Plumb.Timing.Certs.OnewireMaster
