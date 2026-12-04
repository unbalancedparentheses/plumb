import Plumb.Timing.Certs.OnewireMaster.Data

/-! Part 1 of 9 of the certificate of `onewire_master.pasm`: chunks 8 .. 15; generated, do not edit. -/

namespace Plumb.Timing.Certs.OnewireMaster

open Plumb.Timing Plumb.Firmware

theorem part1 : partOk (romOf words) spec (decodeC certData) 8 1 = true := by
  decide +kernel

end Plumb.Timing.Certs.OnewireMaster
