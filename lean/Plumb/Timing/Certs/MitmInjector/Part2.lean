import Plumb.Timing.Certs.MitmInjector.Data

/-! Part 2 of 5 of the certificate of `mitm_injector.pasm`: chunks 16 .. 23; generated, do not edit. -/

namespace Plumb.Timing.Certs.MitmInjector

open Plumb.Timing Plumb.Firmware

theorem part2 : partOk (romOf words) spec (decodeC certData) 8 2 = true := by
  decide +kernel

end Plumb.Timing.Certs.MitmInjector
