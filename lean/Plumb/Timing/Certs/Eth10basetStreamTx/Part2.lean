import Plumb.Timing.Certs.Eth10basetStreamTx.Data

/-! Part 2 of 4 of the certificate of `eth_10baset_stream_tx.pasm`: chunks 16 .. 23; generated, do not edit. -/

namespace Plumb.Timing.Certs.Eth10basetStreamTx

open Plumb.Timing Plumb.Firmware

theorem part2 : partOk (romOf words) spec (decodeC certData) 8 2 = true := by
  decide +kernel

end Plumb.Timing.Certs.Eth10basetStreamTx
