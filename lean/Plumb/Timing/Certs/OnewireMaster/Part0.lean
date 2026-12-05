import Plumb.Timing.Certs.OnewireMaster.Data

/-! Part 0 of 9 of the certificate of `onewire_master.pasm`: chunks 0 .. 7; generated, do not edit. -/

namespace Plumb.Timing.Certs.OnewireMaster

open Plumb.Timing Plumb.Firmware

theorem part0 : partOk (romOf words) spec (decodeC certData) 8 0 = true := by
  decide +kernel

end Plumb.Timing.Certs.OnewireMaster
