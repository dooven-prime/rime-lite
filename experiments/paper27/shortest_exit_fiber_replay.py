"""Exact shortest-exit fiber replay for Paper XXVII Theorem 4.3."""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent / "results" / "shortest_exit_fiber_replay.json"


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def defect(n, x):
    if x == n - 1:
        return 0
    if x == n - 3:
        return n - 2
    if x == n - 2:
        return n - 3
    return x


def cycle(n, x):
    return (x + 1) % n


def apply_letter(n, letter, state):
    step = cycle if letter == "p" else defect
    return tuple(step(n, y) for y in state)


def mass_of(state):
    n = len(state)
    mass = [0] * n
    for y in state:
        mass[y] += 1
    return tuple(mass)


def rank_of(mass):
    return sum(1 for value in mass if value)


def push_mass(n, letter, mass):
    step = cycle if letter == "p" else defect
    out = [0] * n
    for y, value in enumerate(mass):
        out[step(n, y)] += value
    return tuple(out)


def carrier_map(n):
    state = tuple(range(n))
    for letter in "dp2dp2d".replace("p2", "pp"):
        state = apply_letter(n, letter, state)
    return state


def run_word(n, word, state):
    for letter in word:
        state = apply_letter(n, letter, state)
    return state


def packet_at(n, word, coord=0):
    image = run_word(n, word, carrier_map(n))
    return tuple(sorted(s for s, y in enumerate(image) if y == coord))


def mu0(n):
    return mass_of(carrier_map(n))


def mu_pre(n):
    mass = [1] * n
    for y in (3, 4, 6):
        mass[y] = 2
    for y in (1, 2, 5):
        mass[y] = 0
    return tuple(mass)


def mu_t(n):
    if n == 7:
        return (4, 0, 0, 2, 1, 0, 0)
    if n == 8:
        return (3, 1, 0, 0, 2, 2, 0, 0)
    return push_mass(n, "d", mu_pre(n))


def word_text(word):
    return "".join(word)


def parse_word(text):
    return tuple(text)


def expected_witnesses(n):
    if n == 7:
        return ("pdpdpdpdpd", "dpdpdpdpd")  # placeholders replaced below
    if n == 8:
        return ("ppppppdpdppp d".replace(" ", ""), "ppppp dpppppp d".replace(" ", ""), "pdpdpdpdppppd")
    return (
        "p" * (n - 1) + "dd" + "ppp" + "d",
        "pd" + "p" * (n - 2) + "d" + "ppp" + "d",
    )


def manuscript_witnesses(n):
    if n == 7:
        return ("p" * 5 + "d" + "p" * 3 + "d", "dpd" + "p" * 2 + "d" + "p" * 3 + "d")
    if n == 8:
        return (
            "p" * 6 + "dpd" + "p" * 3 + "d",
            "p" * 5 + "d" + "p" * 6 + "d",
            "pd" * 4 + "p" * 4 + "d",
        )
    return expected_witnesses(n)


def shortest_exits(n, limit=None):
    start = mu0(n)
    target = mu_t(n)
    rank0 = rank_of(start)
    parents = {start: []}
    dist = {start: 0}
    queue = deque([start])
    exits = defaultdict(list)
    while queue:
        mass = queue.popleft()
        d = dist[mass]
        if limit is not None and d > limit:
            continue
        for letter in "pd":
            nxt = push_mass(n, letter, mass)
            rnk = rank_of(nxt)
            if rnk == rank0:
                if nxt not in dist:
                    dist[nxt] = d + 1
                    parents[nxt] = [(mass, letter)]
                    queue.append(nxt)
                elif dist[nxt] == d + 1:
                    parents[nxt].append((mass, letter))
            elif rnk == rank0 - 1 and nxt == target:
                exits[d + 1].append((mass, letter))
    require(exits, f"no strict exit found for n={n}")
    shortest = min(exits)
    words = []

    def unwind(mass, suffix):
        if mass == start:
            words.append(suffix)
            return
        for prev, letter in parents[mass]:
            unwind(prev, letter + suffix)

    for pre, letter in exits[shortest]:
        unwind(pre, letter)
    unique = sorted(set(words))
    return shortest, unique, dist, parents


def template_word(n, stall, alpha, beta):
    letters = []
    # Build the unique length-(n+4) candidate with optional stall.
    # Positions are 0-based along the pre-exit word.
    free = {n - 3: alpha, n - 1: beta}
    stall_letter_at = None
    if stall is None:
        length = n + 4
        for i in range(length):
            letters.append(free.get(i, "p"))
        return "".join(letters)
    # One stall: length n+4, exactly one non-advance step.
    # Reconstruct by lifted position of token 0.
    pos = 0
    stalled = False
    word = []
    for _ in range(n + 4):
        residue = pos % n
        if (not stalled) and pos == stall:
            # stall letter is the unique letter that does not advance
            if residue in (n - 3, n - 1):
                letter = "p"  # d advances at these residues
            elif residue == n - 2:
                letter = "d"  # wait, d decreases; stall is the non-advance letter
                # At n-2, p advances and d goes backward. Neither is a stall of displacement 0.
                letter = None
            else:
                letter = "d"
            require(letter is not None, f"illegal stall residue n={n} stall={stall}")
            word.append(letter)
            stalled = True
            # displacement 0
        else:
            if residue in (n - 3, n - 1):
                # choose the free letter matching the remaining free slots in order
                word.append("?")
            else:
                word.append("p")
            pos += 1
    require(stalled, f"stall {stall} never occurred for n={n}")
    # Fill free letters in chronological order of free residues that advanced.
    filled = []
    free_letters = [alpha, beta]
    idx = 0
    for letter in word:
        if letter == "?":
            filled.append(free_letters[idx])
            idx += 1
        else:
            filled.append(letter)
    require(idx == 2, f"expected two free letters, got {idx} for n={n} stall={stall}")
    return "".join(filled)


def lifted_step(n, letter, x):
    if letter == "p":
        return x + 1
    residue = x % n
    if residue in (n - 3, n - 1):
        return x + 1
    if residue == n - 2:
        return x - 1
    return x


def classify_template(n, word):
    require(len(word) == n + 4, f"bad template length {word}")
    mass = mu0(n)
    pos = 0
    stalls = []
    free = []
    for i, letter in enumerate(word):
        nxt = push_mass(n, letter, mass)
        if rank_of(nxt) != rank_of(mu0(n)):
            return {"status": "rank_drop", "coord": None, "got": None, "want": None}
        new_pos = lifted_step(n, letter, pos)
        if new_pos == pos:
            stalls.append(pos)
        elif new_pos == pos + 1 and (pos % n) in (n - 3, n - 1):
            free.append(letter)
        elif new_pos != pos + 1:
            return {"status": "illegal_step", "coord": None, "got": None, "want": None}
        mass = nxt
        pos = new_pos
    target = mu_pre(n)
    if mass == target:
        return {"status": "hit", "stalls": stalls, "free": free, "endpoint": pos}
    mismatch = next(y for y in range(n) if mass[y] != target[y])
    return {
        "status": "mass_mismatch",
        "coord": mismatch,
        "got": mass[mismatch],
        "want": target[mismatch],
        "stalls": stalls,
        "free": free,
        "endpoint": pos,
    }


def enumerate_templates(n):
    rows = []
    # no stall
    for alpha in "pd":
        for beta in "pd":
            word = "p" * (n - 3) + alpha + "p" + beta + "p" * 4
            rows.append((None, alpha + beta, word, classify_template(n, word)))
    for stall in (0, 1, n - 4, n, n + 1, n + 2, n + 3):
        for alpha in "pd":
            for beta in "pd":
                word = template_word(n, stall, alpha, beta)
                rows.append((stall, alpha + beta, word, classify_template(n, word)))
    return rows


def check_witness_packets(n, words):
    packets = {word: packet_at(n, word) for word in words}
    require(len(set(packets.values())) == len(words), f"packets not injective at n={n}: {packets}")
    return {word: list(packets[word]) for word in words}


def early_stall_rank_drop(n, stall):
    """A stall at an excluded early position drops rank on the first d."""
    mass = mu0(n)
    for _ in range(stall):
        mass = push_mass(n, "p", mass)
        require(rank_of(mass) == rank_of(mu0(n)), f"prefix rank drop n={n} stall={stall}")
    nxt = push_mass(n, "d", mass)
    return rank_of(nxt) < rank_of(mu0(n))


def main():
    from shortest_exit_fiber_affine import classify_all_n, cross_check

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-result", action="store_true", help="replace the retained replay result")
    args = parser.parse_args()
    report = {
        "status": "PASS",
        "bfs": {},
        "templates": {},
        "affine_n_ge_100": {},
        "n8_packets": {},
        "excluded_early_stalls": {},
    }
    for n in range(7, 14):
        length, words, _, _ = shortest_exits(n)
        expected = manuscript_witnesses(n)
        require(sorted(words) == sorted(expected), f"BFS fiber mismatch n={n}: {words} vs {expected}")
        packets = check_witness_packets(n, words)
        report["bfs"][str(n)] = {
            "length": length,
            "count": len(words),
            "words": words,
            "packets": packets,
        }
    # n=9 complete fiber by BFS as well; already included.
    survivors_expected = {
        None: {},
        1: {"pd"},
        10: {"pd"},  # stall n for generic n; rewritten per n
    }
    for n in list(range(10, 100)) + [100, 101, 128, 199, 256]:
        rows = enumerate_templates(n)
        require(len(rows) == 32, f"template count {len(rows)} at n={n}")
        hits = []
        table = []
        for stall, ab, word, info in rows:
            table.append(
                {
                    "stall": stall,
                    "letters": ab,
                    "word": word,
                    "status": info["status"],
                    "coord": info.get("coord"),
                    "got": info.get("got"),
                    "want": info.get("want"),
                }
            )
            if info["status"] == "hit":
                hits.append(word + "d")
        expected = list(manuscript_witnesses(n))
        require(sorted(hits) == sorted(expected), f"template survivors n={n}: {hits}")
        if n in (10, 11, 20, 99):
            report["templates"][str(n)] = table
        # Early stalls other than 0, 1, n-4 drop rank at the stall letter.
        bad_early = [s for s in range(2, n - 4) if not early_stall_rank_drop(n, s)]
        require(not bad_early, f"early stall survived n={n}: {bad_early}")
        if n in (10, 20, 99):
            report["excluded_early_stalls"][str(n)] = list(range(2, n - 4))
        # also confirm BFS agrees for moderate n
        if n <= 12:
            length, words, _, _ = shortest_exits(n)
            require(sorted(words) == sorted(expected), f"BFS/template disagree n={n}")
    affine_rows = cross_check((100, 101, 128, 199, 256))
    report["affine_n_ge_100"] = affine_rows
    hits = [row for row in affine_rows if row["status"] == "hit"]
    require({(row["stall"], row["letters"]) for row in hits} == {(1, "pd"), ("n", "pd")},
            f"affine survivors {hits}")
    # packet table for n=8
    report["n8_packets"] = {
        word: list(packet_at(8, word)) for word in manuscript_witnesses(8)
    }
    require(report["n8_packets"]["ppppppdpdpppd"] == [2, 3, 4], "n=8 w1 packet")
    require(report["n8_packets"]["pppppdppppppd"] == [0, 2, 7], "n=8 w2 packet")
    require(report["n8_packets"]["pdpdpdpdppppd"] == [1, 3, 4], "n=8 w3 packet")
    for n in range(7, 31):
        check_witness_packets(n, manuscript_witnesses(n))
    if args.write_result:
        OUT.parent.mkdir(parents=True, exist_ok=True)
        OUT.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    else:
        require(json.loads(OUT.read_bytes()) == report, "retained replay result differs")
    print(json.dumps({"status": "PASS", "bfs_counts": {k: v["count"] for k, v in report["bfs"].items()}}, indent=2))


if __name__ == "__main__":
    main()
