import Plumb.Timing.Certs.MitmInjector.Data

/-! Part 0 of 5 of the certificate of `mitm_injector.pasm`: chunks 0 .. 7; generated, do not edit. -/

namespace Plumb.Timing.Certs.MitmInjector

open Plumb.Timing Plumb.Firmware

theorem part0 : partOk (romOf words) spec (decodeC certData) 8 0 = true := by
  decide +kernel

end Plumb.Timing.Certs.MitmInjector
