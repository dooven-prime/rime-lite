# Farey Bad-Prime Depth Controls

Companion to the [unnumbered reading draft](../../papers/unnumbered/farey_bad_prime_depth/README.md).
Run from the repository root:

```sh
python -O -B experiments/farey_bad_prime_depth/farey_moment_certificate.py
python -O -B experiments/farey_bad_prime_depth/validate_prime_instability_depth.py
python -O -B experiments/farey_bad_prime_depth/farey-bfs-check.py
```

The first command checks the two integer matrix comparisons of Section 5.1.
The second replays the small-depth census in `results/kappa_finite_v1.json`
and compares its spectra and bad-prime sets with the
[Paper XXII v2.0 result](https://github.com/dooven-prime/rime-lite/blob/paper22-v2.0/experiments/paper22/results/sharp_stability_v2.json).
Use `--paper22-results` to supply that file separately. The third checks
that the full CSV lists every prime through 200,000 and independently
recomputes the depths for primes through 10,000 on the projective line.

The [full census](results/farey-prime-depth-through-200000.csv) records the
first divisibility depth `k`, Fibonacci lower bound `kF`, and a witness
`(mult, other)`; `mult` is the coordinate divisible by `p`, not the
multiplier. The last two fields record the minimum depth and other
coordinate of an exact-denominator witness. To regenerate the CSV on a
POSIX system with a C++17 compiler, write to a temporary directory and
compare with the retained file:

```sh
tmp=$(mktemp -d)
g++ -O3 -std=c++17 experiments/farey_bad_prime_depth/farey-census.cpp -o "$tmp/farey-census"
"$tmp/farey-census" > "$tmp/census.csv"
cmp "$tmp/census.csv" experiments/farey_bad_prime_depth/results/farey-prime-depth-through-200000.csv
```
