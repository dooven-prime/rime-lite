# Fusion-Log Representation Controls

[Reading draft](../../papers/unnumbered/fusion_log_representation/README.md) |
[Original companion note](COMPANION.md) |
[Replay baseline](results/geometric-fourier-replay.v1.json)

Replay with Python 3.9 or later, from this directory:

```sh
python -O -B replay.py
```

This enumerates every reachable log/placement pair under the raw
rotation and collapse letters for each start in the grid. A
log stores the ordered parent masks of each effective fusion; the
ports and merged packet are determined by those parents. The script
checks prefix dimensions, free positive-depth actions, and exact
Fourier multiplicities via orbit stabilizers and the Ramanujan formula.
It covers all ranks for `t=1..6` and `n=max(3,t)`, plus four cases with
initial holes. These are finite checks of the geometric tower, not a
proof of the general results or a replay of the log-only Specht decomposition.

The 25 mathematical rows agree with the original exploration's v3
receipt. This baseline is generated from the raw transitions, without
importing Paper XLIV code, reading older receipts, or building Lean.
The default command verifies it without writing files. To generate
another copy, use `python -O -B replay.py --write-new PATH` with a new
file path in an existing directory.
