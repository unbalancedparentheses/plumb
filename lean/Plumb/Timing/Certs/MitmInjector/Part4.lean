import Plumb.Timing.Certs.MitmInjector.Data

/-! Part 4 of 5 of the certificate of `mitm_injector.pasm`: chunks 32 .. 39; generated, do not edit. -/

namespace Plumb.Timing.Certs.MitmInjector

open Plumb.Timing Plumb.Firmware

theorem part4 : partOk (romOf words) spec (decodeC certData) 8 4 = true := by
  decide +kernel

end Plumb.Timing.Certs.MitmInjector
