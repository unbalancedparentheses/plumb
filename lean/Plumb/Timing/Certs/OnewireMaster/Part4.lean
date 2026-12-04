import Plumb.Timing.Certs.OnewireMaster.Data

/-! Part 4 of 9 of the certificate of `onewire_master.pasm`: chunks 32 .. 39; generated, do not edit. -/

namespace Plumb.Timing.Certs.OnewireMaster

open Plumb.Timing Plumb.Firmware

theorem part4 : partOk (romOf words) spec (decodeC certData) 8 4 = true := by
  decide +kernel

end Plumb.Timing.Certs.OnewireMaster
