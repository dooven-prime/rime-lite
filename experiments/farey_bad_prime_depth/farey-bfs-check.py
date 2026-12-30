"""Independently check census depths by projective-line breadth-first search."""

import argparse
from collections import deque
import csv
from pathlib import Path

from prime_instability_depth import primes_upto

CSV_PATH = Path(__file__).resolve().parent / "results" / "farey-prime-depth-through-200000.csv"
PRIME_CUTOFF = 200_000
BFS_CUTOFF = 10_000


def axes_depth(p: int) -> int:
    inv = [0] * p
    inv[1] = 1
    for a in range(2, p):
        inv[a] = -(p // a) * inv[p % a] % p

    # Start at [1:1] at Farey depth one; p denotes the point at infinity.
    queue = deque([(1, 1)])
    seen = {1}
    while queue:
        x, depth = queue.popleft()
        if x in (0, p):
            return depth
        for y in ((x + 1) % p, p if x == p - 1 else x * inv[x + 1] % p):
            if y not in seen:
                seen.add(y)
                queue.append((y, depth + 1))
    raise ValueError(f"neither axis reachable for p={p}")


def main(csv_path: Path) -> None:
    with csv_path.open(encoding="utf-8", newline="") as census:
        rows = [(int(row["p"]), int(row["k"])) for row in csv.DictReader(census)]
    if [p for p, _ in rows] != primes_upto(PRIME_CUTOFF):
        raise ValueError(f"census must list every prime through {PRIME_CUTOFF} once in order")

    checked = 0
    for p, expected in rows:
        if p > BFS_CUTOFF:
            break
        depth = axes_depth(p)
        if depth != expected:
            raise ValueError(f"BFS depth differs for p={p}: got {depth}, census has {expected}")
        checked += 1
    print(f"PASS: projective BFS depths agree for all {checked:,} primes through {BFS_CUTOFF:,}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", type=Path, default=CSV_PATH, help="path to the full census CSV")
    main(parser.parse_args().csv)
