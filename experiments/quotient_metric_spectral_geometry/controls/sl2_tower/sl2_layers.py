"""Exact bounded controls for the four marked elementary SL(2) generators."""

import argparse
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from itertools import product
import json
from math import isqrt


IDENTITY = (1, 0, 0, 1)
MARKS = {
    "U": (1, 1, 0, 1),
    "u": (1, -1, 0, 1),
    "V": (1, 0, 1, 1),
    "v": (1, 0, -1, 1),
}
DEFAULT_MAX_VERTICES = 150_000


def validate_level(p, j):
    if p < 3 or p % 2 == 0 or any(p % a == 0 for a in range(3, isqrt(p) + 1, 2)):
        raise ValueError("p must be an odd prime")
    if j < 2:
        raise ValueError("an adjacent layer requires j >= 2")


def reduce(g, modulus):
    return tuple(x % modulus for x in g)


def mul(g, h, modulus):
    a, b, c, d = g
    e, f, k, l = h
    return ((a * e + b * k) % modulus, (a * f + b * l) % modulus,
            (c * e + d * k) % modulus, (c * f + d * l) % modulus)


def inverse(g, modulus):
    a, b, c, d = g
    return (d, -b % modulus, -c % modulus, a)


def conjugate(g, h, modulus):
    return mul(mul(g, h, modulus), inverse(g, modulus), modulus)


def replay(word, modulus):
    g = IDENTITY
    for mark in word:
        g = mul(g, MARKS[mark], modulus)
    return g


def group_order(p, j):
    return p ** (3 * (j - 1)) * p * (p * p - 1)


@dataclass(slots=True)
class Route:
    length: int
    multiplicity: int
    parent: tuple | None
    last: str


def shortest_routes(modulus, expected_order):
    """Finish an entire BFS, counting distinct literal words at first arrival."""
    paths = {IDENTITY: Route(0, 1, None, "")}
    queue = deque([IDENTITY])
    while queue:
        g = queue.popleft()
        rec = paths[g]
        for mark, generator in MARKS.items():
            h = mul(g, generator, modulus)
            if h not in paths:
                paths[h] = Route(rec.length + 1, rec.multiplicity, g, mark)
                queue.append(h)
            elif paths[h].length == rec.length + 1:
                paths[h].multiplicity += rec.multiplicity
    if len(paths) != expected_order:
        raise RuntimeError(f"closed graph size {len(paths)} != SL2 order {expected_order}")
    return paths


def representative(paths, g):
    letters = []
    while (rec := paths[g]).parent is not None:
        letters.append(rec.last)
        g = rec.parent
    return "".join(reversed(letters))


def marked_layers(modulus, limit, marks=MARKS):
    """Exact-length walk counts, including revisits, separate from BFS minima."""
    counts = {IDENTITY: 1}
    yield counts
    for _ in range(limit):
        next_counts = defaultdict(int)
        for g, n in counts.items():
            for generator in marks.values():
                next_counts[mul(g, generator, modulus)] += n
        counts = dict(next_counts)
        yield counts


def tangent_matrix(t):
    a, b, c = t
    return (a, b, c, -a)


def kernel_element(t, p, j):
    step = p ** (j - 1)
    return reduce(tuple(e + step * a for e, a in zip(IDENTITY, tangent_matrix(t))), step * p)


def is_square_unit(a, p):
    return pow(a % p, (p - 1) // 2, p) == 1


def adjoint_label(t, p):
    a, b, c = t
    if not (a or b or c):
        return "zero"
    disc = (a * a + b * c) % p
    if disc:
        return f"{'split' if is_square_unit(disc, p) else 'nonsplit'}:{disc}"
    return f"nilpotent:{'square' if is_square_unit(b or -c, p) else 'nonsquare'}"


def verify_adjoint_orbits(p):
    """Compare labels with actual graph orbits under adjoint U,u,V,v."""
    remaining = set(product(range(p), repeat=3))
    sizes = {}
    while remaining:
        start = min(remaining)
        label = adjoint_label(start, p)
        if label in sizes:
            raise RuntimeError(f"label {label} groups multiple actual orbits")
        remaining.remove(start)
        queue = deque([start])
        count = 0
        while queue:
            t = queue.popleft()
            count += 1
            for generator in MARKS.values():
                s = conjugate(reduce(generator, p), tangent_matrix(t), p)[:3]
                if adjoint_label(s, p) != label:
                    raise RuntimeError(f"adjoint label changed on {t} -> {s}")
                if s in remaining:
                    remaining.remove(s)
                    queue.append(s)
        if label == "zero":
            expected = 1
        elif label.startswith("nilpotent:"):
            expected = (p * p - 1) // 2
        elif label.startswith("split:"):
            expected = p * (p + 1)
        else:
            expected = p * (p - 1)
        if count != expected:
            raise RuntimeError(f"adjoint orbit size {count} != {expected} for {label}")
        sizes[label] = count
    if len(sizes) != p + 2:
        raise RuntimeError("unexpected number of adjoint orbits")
    return sizes


def conjugator_word(source, target, p):
    """Follow the adjoint graph and keep the generator product in correct order."""
    queue = deque([(source, "")])
    seen = {source}
    while queue:
        t, word = queue.popleft()
        if t == target:
            return word
        for mark, generator in MARKS.items():
            s = conjugate(reduce(generator, p), tangent_matrix(t), p)[:3]
            if s not in seen:
                seen.add(s)
                queue.append((s, mark + word))
    raise RuntimeError("no conjugator found for declared common orbit")


def scan_layer(p, j, max_vertices=DEFAULT_MAX_VERTICES):
    # Refuse oversized input before computing an unnecessarily large power.
    if max_vertices < 1 or p > max_vertices or j > max_vertices.bit_length():
        raise ValueError("layer exceeds vertex budget")
    validate_level(p, j)
    order = group_order(p, j)
    if order > max_vertices:
        raise ValueError(f"layer has {order} vertices, budget is {max_vertices}")
    sizes = verify_adjoint_orbits(p)
    modulus, lower = p ** j, p ** (j - 1)
    high = shortest_routes(modulus, order)
    low = shortest_routes(lower, group_order(p, j - 1))
    action = low if j == 2 else shortest_routes(p, group_order(p, 1))
    action_diameter = max(rec.length for rec in action.values())
    kernel = defaultdict(list)
    for t in product(range(p), repeat=3):
        kernel[adjoint_label(t, p)].append((t, kernel_element(t, p, j)))
    sigma = min(high[g].length for bucket in kernel.values() for _, g in bucket if g != IDENTITY)
    radius = max(high[g].length for bucket in kernel.values() for _, g in bucket)
    premiums = Counter()
    fibre_sizes = Counter()
    for g, rec in high.items():
        y = reduce(g, lower)
        fibre_sizes[y] += 1
        premiums[rec.length - low[y].length] += 1
    if len(fibre_sizes) != len(low) or set(fibre_sizes.values()) != {p ** 3}:
        raise RuntimeError("wrong fibre sizes")
    if min(premiums) != 0 or max(premiums) != radius:
        raise RuntimeError("quotient or kernel radius premium invariant failed")

    def describe(entry):
        t, g = entry
        rec = high[g]
        word = representative(high, g)
        if len(word) != rec.length or replay(word, modulus) != g:
            raise RuntimeError("BFS witness failed independent replay")
        return {"tangent": t, "element": g, "distance": rec.length,
                "shortest_words": rec.multiplicity, "word": word}

    orbits = {}
    max_spread = 0
    for label, entries in sorted(kernel.items()):
        if len(entries) != sizes[label]:
            raise RuntimeError("kernel and adjoint orbit sizes disagree")
        hist = Counter(high[g].length for _, g in entries)
        counts = Counter(high[g].multiplicity for _, g in entries)
        orbits[label] = {
            "size": len(entries),
            "distance_histogram": dict(sorted(hist.items())),
            "shortest_word_multiplicity_histogram": dict(sorted(counts.items())),
        }
        max_spread = max(max_spread, max(hist) - min(hist))
        if min(hist) != max(hist):
            a = min(entries, key=lambda item: (high[item[1]].length, item[0]))
            b = min(entries, key=lambda item: (-high[item[1]].length, item[0]))
            word = conjugator_word(a[0], b[0], p)
            h = replay(word, modulus)
            if conjugate(h, a[1], modulus) != b[1]:
                raise RuntimeError("adjoint conjugator did not lift")
            orbits[label]["cost_split"] = {
                "near": describe(a), "far": describe(b), "conjugator_word": word,
                "conjugator": h,
            }
    if max_spread > 2 * action_diameter:
        raise RuntimeError("orbit spread exceeds the adjoint quotient bound")
    return {
        "schema": "qmsg3-sl2-adjacent-layer.v1",
        "p": p, "j": j, "modulus": modulus, "quotient_modulus": lower,
        "marks": MARKS, "ambient_order": order, "quotient_order": len(low),
        "kernel_order": p ** 3, "kernel_systole": sigma, "kernel_radius": radius,
        "ambient_diameter": max(rec.length for rec in high.values()),
        "adjoint_quotient_diameter": action_diameter, "maximum_orbit_spread": max_spread,
        "lift_premium_histogram": dict(sorted(premiums.items())),
        "orbits": orbits,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prime", type=int, required=True)
    parser.add_argument("--level", type=int, required=True)
    parser.add_argument("--max-vertices", type=int, default=DEFAULT_MAX_VERTICES)
    args = parser.parse_args()
    try:
        report = scan_layer(args.prime, args.level, args.max_vertices)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
