#!/usr/bin/env python3
"""Build the kernel-checked certificates (lean/Plumb/Timing/Certs/) at most JOBS modules at a time.

`lake build` has no job limit, and a plain `lake build Plumb.Timing.CertsAudit` would check every
certificate part at once. This script builds them in layers (data and single-file certificates,
then the parts, then the per-program theorems), each layer in batches of at most `--jobs` modules,
then builds `Plumb.Timing.CertsAudit`, whose `#print axioms` output goes to stdout.
"""
import argparse
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CERTS = os.path.join(ROOT, 'lean', 'Plumb', 'Timing', 'Certs')
PREFIX = 'Plumb.Timing.Certs.'


def layers():
    data, parts, tops = [], [], []
    for f in sorted(os.listdir(CERTS)):
        p = os.path.join(CERTS, f)
        if f.endswith('.lean'):
            stem = f[:-5]
            (tops if os.path.isdir(os.path.join(CERTS, stem)) else data).append(PREFIX + stem)
        elif os.path.isdir(p):
            for g in sorted(os.listdir(p)):
                if g.endswith('.lean'):
                    mod = f'{PREFIX}{f}.{g[:-5]}'
                    (data if g == 'Data.lean' else parts).append(mod)
    return [data, parts, tops]


def build(mods):
    r = subprocess.run(['lake', 'build', *mods], cwd=ROOT, capture_output=True, text=True)
    out = r.stdout + r.stderr
    if r.returncode != 0:
        sys.stdout.write(out)
        sys.exit(f'error: lake build failed for {" ".join(mods)}')
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--jobs', type=int, default=4)
    jobs = max(1, ap.parse_args().jobs)
    for layer in layers():
        for i in range(0, len(layer), jobs):
            batch = layer[i:i + jobs]
            print('building ' + ' '.join(m[len(PREFIX):] for m in batch), file=sys.stderr, flush=True)
            build(batch)
    sys.stdout.write(build(['Plumb.Timing.CertsAudit']))


if __name__ == '__main__':
    main()
