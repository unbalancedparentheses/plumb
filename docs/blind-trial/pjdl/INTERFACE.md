# PJDL on Plumb: interface (implementer)

Program: `firmware/programs/blind_pjdl.pasm` (64 words, lane 2). Protocol: PJDL v5.0
(PJON Padded Jittering Data Link), **mode 1**, Plumb as the **transmitter** of a frame, then
receiver of the synchronous response (acknowledgement). All times are chip cycles at 50 MHz
(1 cycle = 20 ns).

## Lane and pins

- **Lane 2 only.** Lane enable mask `0b0100`. Default (identity) crossbar; nothing to configure.
- **Bus = `uio[0]`** (lane 2 logical pin 0): the chip drives `uio_out[0]` when `uio_oe[0] = 1`
  and reads the bus on `uio_in[0]`.
- Electrical model: PJDL single wire with a **pull-down**. The chip drives the bus push-pull
  (high or low) while it sends a frame and its keep-busy pulses, and **releases** it
  (`uio_oe[0] = 0`) otherwise. A released bus reads low unless the far end drives it high.
  Bus level for a far-end model:
  `bus = (uio_oe[0] ? uio_out[0] : 0) OR far_end_drives_high`
  (the far end must not drive while the chip drives; the protocol keeps them apart).
- `uio[1..3]`, `uo_out`, other lanes: unused (`uio_oe[3:1] = 0`).

## Host interface

Load the program into lane 2, enable live streaming (`0x8`, `stream_en = 1`) if the frame has
more than 2 bytes, enable lane 2. The host pushes bytes into lane 2's 4-deep RX FIFO
(command `0x5`, lane 2), in this order, **per frame**:

| Entry | Meaning |
| --- | --- |
| `N` | number of frame bytes, 1..255 |
| `b0 .. b(N-1)` | the frame bytes, sent in this order, each LSB first. The program sends them as given: building the PJON packet (id, header, length, CRCs) is the host's job. |
| `T` | number of response listen windows (see below). `0` = no synchronous response expected: the bus is released at the end of the frame and nothing else happens. |

FIFO rules (the FIFO holds 4 entries; a push into a full FIFO is dropped; the program pops an
entry when it reads it):

- Up to 4 entries may be queued before the frame starts (e.g. `N, b0, b1, b2`).
- Each further entry may be pushed once an entry has been popped. Pop times are below.
- If a data byte is not in the FIFO when it is needed, the program waits for it, which
  stretches the bit on the wire (a protocol violation): the host must stream in time.
- `T` is read without a validity check at the end of the frame: it **must** be in the FIFO by
  then.

The program then waits for the next `N`.

## What goes on the wire

1. **Carrier sense.** After popping `N`, the program samples the bus every 107 cycles and needs
   255 consecutive low samples (27,285 cycles = 545.7 µs, more than one byte plus the 13 µs
   latency). Any high sample restarts the count. No random back-off is added.
2. The chip then drives the bus low (27,289 cycles after popping `N`) and, 4 cycles later (if
   `b0` is queued), the frame starts.
   Let `t0` = the cycle the first pad rises.
3. **Frame initializer: 3 sync pads**, then every byte as **sync pad + 8 data bits, LSB first**.
   No extended preamble (the first pad is a normal pad, as in PJON's default
   `SWBB_PREAMBLE = 1`).
   - sync pad: high **5500** cycles (110 µs), then low **2200** cycles (44 µs);
   - data bit: **2200** cycles (44 µs), high = 1, low = 0;
   - the last data bit of every byte except the last lasts **2204** cycles (4 cycles of
     program overhead, 0.08 µs; tolerance is +17 µs).
   - So the 3 initializer pads rise at `t0`, `t0+7700`, `t0+15400`; byte 0's pad at `t0+23100`;
     byte `k >= 1`'s pad at `P_k = t0 + 48404 + 25304*(k-1)`.
   - When a byte ends with a 1 bit, that bit and the next sync pad form one long high run
     (2204 + 5500 cycles): as in any PJDL receiver, time the pad from the end of the previous
     byte, not from the rising edge.
4. **End of frame.** The last data bit lasts **2202** cycles; then the chip releases the bus.
   Call this cycle `f` (= `P_last + 25302`, where `P_last` is the rise of the last byte's pad;
   for `N = 1`, `f = t0 + 48402`).

FIFO pop times: `N` at the cycle the program reads it (as soon as lane 2 runs and `N` is
queued); `b_k` two cycles before its sync pad rises (`b0` at `t0 - 2`, `b_k` at `P_k - 2`);
`T` at `f + 2`.

## Synchronous response (if `T > 0`)

The program keeps the bus busy and listens, in `T` windows. Window `k` (1..T) starts with a
sample of the bus at `L_k = f + 261 + 834*(k-1)`:

- If the sample is **low**: if `k < T` the chip drives a **keep-busy pulse** high from
  `L_k + 25` to `L_k + 575` (550 cycles = 11 µs) and releases the bus again (the next window
  starts 259 cycles after that falling edge); if `k = T` it gives up (no response).
- If the sample is **high**, it keeps sampling every 25 cycles. **112 consecutive high samples**
  (the line high for at least ~2775 cycles = 55.5 µs) are taken as the response's first sync
  pad. A low sample before that ends the window as above.
- Once a pad is accepted, the program waits for its falling edge, the rising and falling edge
  of the second sync pad, and samples the response byte's 8 bits at 1100 + 2200·(i+1) cycles
  after that second falling edge (i = 0..7, LSB first; it also samples the pad's low bit at
  +1100 but does not check it).

So the far end responds as the spec says: after a falling edge of the bus (the end of the frame
or of a keep-busy pulse) it sends **sync pad, sync pad, byte** (e.g. `0x06`, PJON ACK), i.e.
high 5500, low 2200, high 5500, low 2200, 8 data bits of 2200 cycles. Starting its first pad
any time while a pulse is high, or within ~250 cycles of the end of the frame or of a pulse,
works: the pad is seen at the next window start. The far end should release the bus after the
last data bit.

Choosing `T` for the PJDL response timeout (20 µs · N + 13 µs = `1000*N + 650` cycles after the
frame): the last window starts at `f + 261 + 834*(T-1)`, so
`T = 1 + ceil((1000*N + 389) / 834)` makes the program listen at least as long as the spec timeout.

**Unchecked waits:** after a pad is accepted the program waits for the three edges with no
time-out. If the far end stops in the middle of a response the lane hangs; recover with a soft
reset (`0x6`).

## What the program reports

`HOST_TX` (read with readback lane 2, `0x7`, then `uo_out` in `cfg_mode`):

- the received response byte (e.g. `0x06` = ACK), written right after its last bit is sampled;
- `0x00` if no response was received (`T = 0`, or all `T` windows passed without one).
  A response byte of `0x00` cannot be told apart from no response.

The value is written once per frame, after the frame (and the response wait) is over, and then
the program waits for the next `N`. It is not cleared at the start of a frame, so the host must
read it only after the frame is over (it knows the timing above). Reading in `cfg_mode` pauses
all lanes, so do not read during a frame.
