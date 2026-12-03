"""Exact kernel distances and shortest-word counts from a bounded half-ball."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations
import json

from sl2_layers import IDENTITY, MARKS, adjoint_label, inverse, mul, reduce, validate_level


def kernel_profiles_from_half_ball(p, j, radius, max_vertices=500_000):
    """Return (distance, multiplicity) records and the half-ball size.

    An absent kernel element has length > 2 * radius, not infinite length.
    """
    if radius < 0 or max_vertices < 1 or p > max_vertices or j > max_vertices.bit_length():
        raise ValueError("invalid radius or vertex budget")
    validate_level(p, j)
    n, d = p ** j, p ** (j - 1)
    routes = {IDENTITY: (0, 1)}
    frontier = [IDENTITY]
    for step in range(1, radius + 1):
        following = []
        for g in frontier:
            count = routes[g][1]
            for mark in MARKS.values():
                h = mul(g, mark, n)
                old = routes.get(h)
                if old is None:
                    if len(routes) == max_vertices:
                        raise ValueError("ambient half-ball exceeds vertex budget")
                    routes[h] = (step, count)
                    following.append(h)
                elif old[0] == step:
                    routes[h] = (step, old[1] + count)
        if not following:
            break
        frontier = following

    fibres = defaultdict(list)
    for g, (cost, count) in routes.items():
        fibres[reduce(g, d)].append((g, cost, count))
    profiles = {IDENTITY: (0, 1)}

    def tally(g, cost, count):
        old = profiles.get(g)
        if old is None or cost < old[0]:
            profiles[g] = (cost, count)
        elif cost == old[0]:
            profiles[g] = (cost, old[1] + count)

    for entries in fibres.values():
        for (a, ca, ma), (b, cb, mb) in combinations(entries, 2):
            if abs(ca - cb) > 1:
                continue
            # An odd split admits only the orientation with the shorter prefix.
            if ca > cb:
                a, b = b, a
            g = mul(inverse(a, n), b, n)
            tally(g, ca + cb, ma * mb)
            if ca == cb:
                tally(inverse(g, n), ca + cb, ma * mb)
    return profiles, len(routes)


def kernel_costs_from_half_ball(p, j, radius, max_vertices=500_000):
    profiles, visited = kernel_profiles_from_half_ball(p, j, radius, max_vertices)
    return {g: cost for g, (cost, _) in profiles.items()}, visited


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prime", type=int, required=True)
    parser.add_argument("--level", type=int, required=True)
    parser.add_argument("--radius", type=int, required=True)
    parser.add_argument("--max-vertices", type=int, default=500_000)
    args = parser.parse_args()
    p, j = args.prime, args.level
    try:
        profiles, visited = kernel_profiles_from_half_ball(p, j, args.radius, args.max_vertices)
    except ValueError as exc:
        parser.error(str(exc))
    d = p ** (j - 1)
    orbits = defaultdict(Counter)
    joint = defaultdict(Counter)
    for (a, b, c, _), (cost, count) in profiles.items():
        label = adjoint_label(((a - 1) // d, b // d, c // d), p)
        orbits[label][cost] += 1
        joint[label][cost, count] += 1
    print(json.dumps({
        "p": p, "level": j, "exact_through": 2 * args.radius,
        "ambient_half_ball_size": visited, "kernel_elements_found": len(profiles),
        "kernel_elements_above_cutoff": p ** 3 - len(profiles),
        "orbit_distance_histograms": {k: dict(sorted(v.items())) for k, v in sorted(orbits.items())},
        "orbit_joint_histograms": {
            k: [{"distance": cost, "multiplicity": count, "elements": size}
                for (cost, count), size in sorted(v.items())]
            for k, v in sorted(joint.items())
        },
    }, indent=2))


if __name__ == "__main__":
    main()
