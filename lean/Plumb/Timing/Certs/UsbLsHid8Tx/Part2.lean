import Plumb.Timing.Certs.UsbLsHid8Tx.Data

/-! Part 2 of 3 of the certificate of `usb_ls_hid8_tx.pasm`: chunks 16 .. 23; generated, do not edit. -/

namespace Plumb.Timing.Certs.UsbLsHid8Tx

open Plumb.Timing Plumb.Firmware

theorem part2 : partOk (romOf words) spec (decodeC certData) 8 2 = true := by
  decide +kernel

end Plumb.Timing.Certs.UsbLsHid8Tx
