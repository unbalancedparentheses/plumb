#!/usr/bin/env python3
"""Draw the blind-trial protocols from a drand beacon round.

Usage:  python3 docs/blind-trial/draw.py            # fetches the round below
        python3 docs/blind-trial/draw.py <hex>      # uses a randomness value you supply

Rule: each protocol in pool.txt gets the key SHA-256(randomness_bytes || name_utf8).
Sort by key (as hex, ascending) and take the first DRAW_COUNT. Anyone can repeat this.
"""
import hashlib
import json
import sys
import urllib.request
from pathlib import Path

# drand mainnet, default chain (pedersen-bls-chained, 30 s period)
CHAIN = "8990e7a9aaed2ffed73dbd7092123d6f289930540d7651336225dc172e51b2ce"
ROUND = 6699566  # published at 2026-12-04 21:00:00 UTC
DRAW_COUNT = 6

pool = [l.strip() for l in (Path(__file__).parent / "pool.txt").read_text().splitlines() if l.strip()]
assert len(pool) == 48, len(pool)

if len(sys.argv) > 1:
    randomness = sys.argv[1]
else:
    url = f"https://api.drand.sh/{CHAIN}/public/{ROUND}"
    with urllib.request.urlopen(url, timeout=30) as r:
        beacon = json.load(r)
    assert beacon["round"] == ROUND, beacon
    randomness = beacon["randomness"]

seed = bytes.fromhex(randomness)
keyed = sorted(pool, key=lambda name: hashlib.sha256(seed + name.encode()).hexdigest())
print(f"drand round {ROUND} randomness {randomness}")
for i, name in enumerate(keyed[:DRAW_COUNT], 1):
    print(f"{i}. {name}")
