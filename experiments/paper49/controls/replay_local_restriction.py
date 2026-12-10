"""Bounded comparisons against XLVIII's frozen raw executor."""

import argparse
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import sys

from local_restriction import LocalRealization, restrict


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def edge_hit(log, edge, n):
    a, b = edge, (edge + 1) % n
    for time, (left, right) in enumerate(log):
        if a in left and b in right:
            return time, a, b
        if b in left and a in right:
            return time, b, a
    return None


def recover_log_and_placement(n, local, atoms, edge_views, pair_views):
    hit = {
        i: event
        for i, view in enumerate(edge_views)
        if (event := edge_hit(local[view].log, i, n)) is not None
    }
    earlier = dict.fromkeys(hit, 0)
    for i, j in combinations(hit, 2):
        log = local[pair_views[min(i, j), max(i, j)]].log
        ti, tj = edge_hit(log, i, n)[0], edge_hit(log, j, n)[0]
        earlier[i] += tj < ti
        earlier[j] += ti < tj
    groups = defaultdict(list)
    for i in hit:
        groups[earlier[i]].append(i)
    packets = [(i,) for i in range(n)]
    log = []
    for _, edges in sorted(groups.items()):
        _, a, b = hit[edges[0]]
        left, right = packets[a], packets[b]
        require(left != right, "duplicate event in recovered log")
        log.append((left, right))
        parent = tuple(sorted(left + right))
        for i in parent:
            packets[i] = parent
    if len(set(packets)) == 1:
        return None, tuple(log)
    placement = [None] * n
    for i, view in enumerate(edge_views):
        if i not in hit:
            for a in (i, (i + 1) % n):
                site = local[view].placement[atoms[view].index(a)]
                for b in packets[a]:
                    require(placement[b] in (None, site), "inconsistent recovered site")
                    placement[b] = site
    require(None not in placement, "missing recovered site")
    return tuple(placement), tuple(log)


def check(n, raw):
    realization = LocalRealization(n)
    atoms = tuple(b.atoms for b in realization.blocks)
    edges = [{i, (i + 1) % n} for i in range(n)]
    edge_views = [next(k for k, r in enumerate(atoms) if e <= set(r)) for e in edges]
    pair_views = {
        (i, j): next(k for k, r in enumerate(atoms) if edges[i] | edges[j] <= set(r))
        for i, j in combinations(range(n), 2)
    }
    quotient = {(None if x.rank == 1 else x.placement, x.log) for x in raw._generated(n)}
    require(
        len(atoms) == (1 if n <= 4 else n * (n - 3) // 2) and len(atoms) == len(set(atoms)),
        "wrong number of restriction blocks",
    )
    for loc, log in quotient:
        local = tuple(restrict(loc, log, r) for r in atoms)
        recovered = recover_log_and_placement(n, local, atoms, edge_views, pair_views)
        require(recovered == (loc, log), "local reconstruction differs from raw state")
        state = raw.State((0,) * n if loc is None else loc, log)
        indices = realization.indices(loc, log)
        for letter in ("p", "d"):
            after = raw.step(state, letter)
            result = realization.indices(after.placement, after.log)
            expected = tuple(getattr(b, letter)[i] for b, i in zip(realization.blocks, indices))
            require(result == expected, "local letter table differs from raw update")

    distinct_pairs = 0
    for i, j in combinations(range(n), 2):
        if edges[i] & edges[j]:
            continue
        a, b = ("p" * ((-k) % n) + "d" + "p" * k for k in (i, j))
        x, y = (raw.run(raw.seed(n), w) for w in (a + b, b + a))
        require(x.placement == y.placement and x.log != y.log, "invalid swapped witness")
        ic, jc = (realization.indices(z.placement, z.log) for z in (x, y))
        require(sum(u != v for u, v in zip(ic, jc)) == 1, "witness meets multiple blocks")
        require(
            sum(b.logs[u] != b.logs[v] for b, u, v in zip(realization.blocks, ic, jc)) == 1,
            "witness meets multiple readout blocks",
        )
        distinct_pairs += 1

    def norm_sq(v):
        return sum(x * x for block in v for x in block)

    def distance_sq(u, v):
        return sum((a - b) ** 2 for x, y in zip(u, v) for a, b in zip(x, y))

    signed = tuple([float(i % 9 - 4) for i in range(len(b.indices))] for b in realization.blocks)
    other = tuple([float(i % 7 - 3) for i in range(len(b.indices))] for b in realization.blocks)
    require(norm_sq(realization.read(signed)) <= norm_sq(signed), "readout norm increased")
    require(
        distance_sq(realization.read(signed), realization.read(other)) <= distance_sq(signed, other),
        "readout expanded on signed inputs",
    )
    seen = {}
    todo = [(0, raw.seed(n), signed, other)]
    while todo:
        length, state, x, y = todo.pop()
        key = None if state.rank == 1 else state.placement, state.log
        require(seen.setdefault(key, x) == x, "right-action relation failed off-code")
        if length < 7:
            for a in ("p", "d"):
                forward, comparison = realization.update(x, a), realization.update(y, a)
                require(distance_sq(forward, comparison) <= distance_sq(x, y), "update expanded")
                todo.append((length + 1, raw.step(state, a), forward, comparison))

    dim = sum(len(b.indices) for b in realization.blocks)
    print(f"n={n}: {len(quotient)} state recoveries, {2*len(quotient)} letter comparisons, "
          f"{distinct_pairs} sharp witnesses for {dim} coordinates")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", type=Path, required=True, help="frozen XLVIII controls directory")
    args = parser.parse_args()
    sys.path.insert(0, str(args.controls.resolve()))
    import circular_log_quotients as raw

    for n in (3, 4, 5):
        check(n, raw)


if __name__ == "__main__":
    main()
