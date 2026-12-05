import Plumb.Timing.Certs.OnewireMaster.Data

/-! Part 2 of 9 of the certificate of `onewire_master.pasm`: chunks 16 .. 23; generated, do not edit. -/

namespace Plumb.Timing.Certs.OnewireMaster

open Plumb.Timing Plumb.Firmware

theorem part2 : partOk (romOf words) spec (decodeC certData) 8 2 = true := by
  decide +kernel

end Plumb.Timing.Certs.OnewireMaster
