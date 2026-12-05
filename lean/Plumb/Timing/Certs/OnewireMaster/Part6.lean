import Plumb.Timing.Certs.OnewireMaster.Data

/-! Part 6 of 9 of the certificate of `onewire_master.pasm`: chunks 48 .. 55; generated, do not edit. -/

namespace Plumb.Timing.Certs.OnewireMaster

open Plumb.Timing Plumb.Firmware

theorem part6 : partOk (romOf words) spec (decodeC certData) 8 6 = true := by
  decide +kernel

end Plumb.Timing.Certs.OnewireMaster
