import Plumb.Timing.Certs.OnewireMaster.Data

/-! Part 8 of 9 of the certificate of `onewire_master.pasm`: chunks 64 .. 71; generated, do not edit. -/

namespace Plumb.Timing.Certs.OnewireMaster

open Plumb.Timing Plumb.Firmware

theorem part8 : partOk (romOf words) spec (decodeC certData) 8 8 = true := by
  decide +kernel

end Plumb.Timing.Certs.OnewireMaster
