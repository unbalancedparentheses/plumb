import Plumb.Timing.Certs.MitmInjector.Data

/-! Part 3 of 5 of the certificate of `mitm_injector.pasm`: chunks 24 .. 31; generated, do not edit. -/

namespace Plumb.Timing.Certs.MitmInjector

open Plumb.Timing Plumb.Firmware

theorem part3 : partOk (romOf words) spec (decodeC certData) 8 3 = true := by
  decide +kernel

end Plumb.Timing.Certs.MitmInjector
