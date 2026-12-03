"""Exact orbit distances after contracting genuine zero-cost symmetries."""

import argparse
from collections import Counter, defaultdict, deque
from itertools import product
import json

from sl2_layers import MARKS, adjoint_label, conjugate, reduce, tangent_matrix, validate_level


def paid_neighbors(t, p):
    for g in MARKS.values():
        yield conjugate(reduce(g, p), tangent_matrix(t), p)[:3]


def free_neighbors(t, p):
    a, b, c = t
    # Negation; conjugation by J and D. Each is involutive on tangents.
    yield (-a % p, -b % p, -c % p)
    yield (-a % p, -c % p, -b % p)
    yield (a, -b % p, -c % p)


def bfs(start, neighbors):
    distance = {start: 0}
    queue = deque([start])
    while queue:
        x = queue.popleft()
        for y in neighbors(x):
            if y not in distance:
                distance[y] = distance[x] + 1
                queue.append(y)
    return distance


def adjoint_metrics(p):
    validate_level(p, 2)
    tangents = list(product(range(p), repeat=3))
    lift = {}
    for t in tangents:
        if t not in lift:
            for s in bfs(t, lambda s: free_neighbors(s, p)):
                lift[s] = t
    quotient = {t: set() for t in set(lift.values())}
    for t in tangents:
        quotient[lift[t]].update(lift[s] for s in paid_neighbors(t, p))

    ambient = defaultdict(list)
    for t in tangents:
        ambient[adjoint_label(t, p)].append(t)

    result = {}
    for orbit, points in sorted(ambient.items()):
        expected = set(points)
        ordinary = 0
        for t in points:
            distances = bfs(t, lambda s: paid_neighbors(s, p))
            if distances.keys() != expected:
                raise RuntimeError(f"wrong marked orbit for {t}: {orbit}")
            ordinary = max(ordinary, max(distances.values()))
        intersections = Counter(lift[t] for t in points)
        classes = intersections.keys()
        weighted = max(max(bfs(t, quotient.__getitem__)[s] for s in classes) for t in classes)
        result[orbit] = {
            "ordinary_diameter": ordinary,
            "zero_cost_diameter": weighted,
            "zero_cost_classes_met": len(classes),
            "zero_cost_intersection_sizes": sorted(intersections.values()),
        }
    return {
        "p": p,
        "free_components": len(quotient),
        "maximum_ordinary_diameter": max(r["ordinary_diameter"] for r in result.values()),
        "maximum_zero_cost_diameter": max(r["zero_cost_diameter"] for r in result.values()),
        "orbits": result,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prime", type=int, choices=(3, 5, 7), required=True)
    args = parser.parse_args()
    print(json.dumps(adjoint_metrics(args.prime), indent=2))


if __name__ == "__main__":
    main()
