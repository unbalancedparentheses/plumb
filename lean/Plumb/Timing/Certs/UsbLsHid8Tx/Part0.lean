import Plumb.Timing.Certs.UsbLsHid8Tx.Data

/-! Part 0 of 3 of the certificate of `usb_ls_hid8_tx.pasm`: chunks 0 .. 7; generated, do not edit. -/

namespace Plumb.Timing.Certs.UsbLsHid8Tx

open Plumb.Timing Plumb.Firmware

theorem part0 : partOk (romOf words) spec (decodeC certData) 8 0 = true := by
  decide +kernel

end Plumb.Timing.Certs.UsbLsHid8Tx
