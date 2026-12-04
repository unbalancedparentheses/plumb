"""
Batched Lean lockstep for long cocotb runs (a helper process of test_blind_cec_checker.py).

stdin: run-length records, one per line: `<first_cycle> <count> <rst> <ui> <uio> <uo> <uio_out> <uio_oe>`
(the last six in hex): for `count` consecutive cycles starting at `first_cycle`, the chip got
inputs (rst, ui, uio) and the RTL produced outputs (uo, uio_out, uio_oe).

It runs `plumb-golden` (argv[1]), feeds it every cycle's inputs and compares every cycle's
outputs with the RTL's. On the first difference it prints `ERR <message>` and exits; at end of
input it prints `OK <cycles compared>`. Running in its own process keeps the golden model fed
while the simulator holds the cocotb process's GIL.
"""

from __future__ import annotations

import queue
import subprocess
import sys
import threading

LINE = 9  # "uu ii oo\n"


def main() -> None:
    golden = subprocess.Popen([sys.argv[1]], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, bufsize=0)
    wq: "queue.Queue" = queue.Queue(maxsize=100_000)
    rq: "queue.Queue" = queue.Queue(maxsize=100_000)
    state = {"err": None, "checked": 0}

    def fail(msg: str) -> None:
        if state["err"] is None:
            state["err"] = msg
            sys.stdout.write(f"ERR {msg}\n")
            sys.stdout.flush()
            golden.kill()

    def writer() -> None:
        try:
            while True:
                item = wq.get()
                if item is None:
                    break
                stim, count = item
                while count and state["err"] is None:
                    n = min(count, 1 << 15)
                    golden.stdin.write(stim * n)
                    count -= n
            golden.stdin.close()
        except OSError as e:
            fail(f"plumb-golden input closed: {e}")

    def read_exact(n: int) -> bytes:
        buf = bytearray()
        while len(buf) < n:
            chunk = golden.stdout.read(n - len(buf))
            if not chunk:
                break
            buf += chunk
        return bytes(buf)

    def reader() -> None:
        while True:
            item = rq.get()
            if item is None:
                return
            first, count, stim, exp = item
            done = 0
            while done < count:
                n = min(count - done, 1 << 15)
                got = read_exact(n * LINE)
                if got != exp * n:
                    i = 0
                    while i < n and got[i * LINE:(i + 1) * LINE] == exp:
                        i += 1
                    g = got[i * LINE:(i + 1) * LINE].decode(errors="replace").strip()
                    if not g:
                        g = "<no output: " + golden.stderr.read().decode(errors="replace")[:300].strip() + ">"
                    fail(f"LOCKSTEP DIVERGENCE at cycle {first + done + i} (stimulus "
                         f"{stim.decode().strip()}): RTL uo/uio_out/uio_oe = {exp.decode().strip()}, Lean = {g}")
                    return
                done += n
                state["checked"] += n

    tw = threading.Thread(target=writer, daemon=True)
    tr = threading.Thread(target=reader, daemon=True)
    tw.start()
    tr.start()
    for line in sys.stdin:
        if state["err"] is not None:
            break
        p = line.split()
        if not p:
            continue
        first, count = int(p[0]), int(p[1])
        rst, ui, uio, uo, uo2, oe = (int(x, 16) for x in p[2:8])
        stim = f"{rst} {ui:02x} {uio:02x}\n".encode()
        exp = f"{uo:02x} {uo2:02x} {oe:02x}\n".encode()
        wq.put((stim, count))
        rq.put((first, count, stim, exp))
    wq.put(None)
    rq.put(None)
    tr.join()
    if state["err"] is None:
        sys.stdout.write(f"OK {state['checked']}\n")
        sys.stdout.flush()
    golden.wait(timeout=30)


if __name__ == "__main__":
    main()
