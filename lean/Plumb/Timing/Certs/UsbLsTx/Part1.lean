import Plumb.Timing.Certs.UsbLsTx.Data

/-! Part 1 of 2 of the certificate of `usb_ls_tx.pasm`: chunks 8 .. 15; generated, do not edit. -/

namespace Plumb.Timing.Certs.UsbLsTx

open Plumb.Timing Plumb.Firmware

theorem part1 : partOk (romOf words) spec (decodeC certData) 8 1 = true := by
  decide +kernel

end Plumb.Timing.Certs.UsbLsTx
