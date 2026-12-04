import Plumb.Timing.Certs.MitmInjector.Data

/-! Part 1 of 5 of the certificate of `mitm_injector.pasm`: chunks 8 .. 15; generated, do not edit. -/

namespace Plumb.Timing.Certs.MitmInjector

open Plumb.Timing Plumb.Firmware

theorem part1 : partOk (romOf words) spec (decodeC certData) 8 1 = true := by
  decide +kernel

end Plumb.Timing.Certs.MitmInjector
