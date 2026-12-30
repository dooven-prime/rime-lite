"""Uniform affine evaluation of the 32 shortest-exit templates for every n >= 100."""

from __future__ import annotations


N_MIN = 100
NEAR = 20


def require(condition, message):
    if not condition:
        raise AssertionError(message)


class Coord:
    """Residue class that is uniform for every n >= N_MIN.

    C(k) is the constant residue k. R(k) is the residue n+k with k < 0.
    """

    def __init__(self, kind, value):
        self.kind = kind
        self.value = value
        if kind == "C":
            require(0 <= value <= NEAR, f"constant window overflow: {value}")
        elif kind == "R":
            require(-NEAR <= value <= -1, f"relative window overflow: {value}")
        else:
            raise AssertionError(f"unknown coord kind {kind}")

    def key(self):
        return (self.kind, self.value)

    def eval(self, n):
        return self.value if self.kind == "C" else n + self.value

    def rotate(self, shift):
        if self.kind == "C":
            image = self.value + shift
            if image >= 0:
                return Coord("C", image)
            return Coord("R", image)
        image = self.value + shift
        if image <= -1:
            return Coord("R", image)
        return Coord("C", image)


C0 = Coord("C", 0)
R1 = Coord("R", -1)
R2 = Coord("R", -2)
R3 = Coord("R", -3)


def start_exceptions():
    return {
        Coord("C", 0).key(): 2,
        Coord("C", 1).key(): 0,
        Coord("C", 2).key(): 2,
        Coord("C", 3).key(): 0,
        Coord("C", 4).key(): 2,
        R1.key(): 0,
    }


def target_exceptions():
    return {
        Coord("C", 1).key(): 0,
        Coord("C", 2).key(): 0,
        Coord("C", 3).key(): 2,
        Coord("C", 4).key(): 2,
        Coord("C", 5).key(): 0,
        Coord("C", 6).key(): 2,
    }


def get_mass(exceptions, coord):
    return exceptions.get(coord.key(), 1)


def set_mass(exceptions, coord, value):
    if value == 1:
        exceptions.pop(coord.key(), None)
    else:
        exceptions[coord.key()] = value


def rotate_exceptions(exceptions, shift):
    out = {}
    for key, value in exceptions.items():
        dst = Coord(*key).rotate(shift)
        require(dst.key() not in out, "rotation collision")
        out[dst.key()] = value
    return out


def push_p(exceptions):
    return rotate_exceptions(exceptions, 1)


def push_d(exceptions):
    mass0 = get_mass(exceptions, C0)
    mass_last = get_mass(exceptions, R1)
    if mass0 > 0 and mass_last > 0:
        return None
    out = dict(exceptions)
    mass_m3 = get_mass(exceptions, R3)
    mass_m2 = get_mass(exceptions, R2)
    set_mass(out, C0, mass0 + mass_last)
    set_mass(out, R1, 0)
    set_mass(out, R2, mass_m3)
    set_mass(out, R3, mass_m2)
    return out


def push_letter(exceptions, letter):
    if letter == "p":
        return push_p(exceptions)
    if letter == "d":
        return push_d(exceptions)
    raise AssertionError(letter)


def symbolic_word(stall, alpha, beta):
    """Block word independent of n, valid for every n >= 10."""
    if stall is None:
        return [("rot", -3), ("let", alpha), ("let", "p"), ("let", beta), ("rot", 4)]
    if stall == 0:
        return [("let", "d"), ("rot", -3), ("let", alpha), ("let", "p"), ("let", beta), ("rot", 3)]
    if stall == 1:
        return [("let", "p"), ("let", "d"), ("rot", -4), ("let", alpha), ("let", "p"),
                ("let", beta), ("rot", 3)]
    if stall == "n-4":
        return [("rot", -4), ("let", "d"), ("let", "p"), ("let", alpha), ("let", "p"),
                ("let", beta), ("rot", 3)]
    if stall in ("n", "n+1", "n+2", "n+3"):
        tail = ["p", "p", "p", "p"]
        tail[{"n": 0, "n+1": 1, "n+2": 2, "n+3": 3}[stall]] = "d"
        return [("rot", -3), ("let", alpha), ("let", "p"), ("let", beta), ("lets", "".join(tail))]
    raise AssertionError(stall)


def expand_blocks(n, blocks):
    letters = []
    for kind, value in blocks:
        if kind == "let":
            letters.append(value)
        elif kind == "lets":
            letters.extend(value)
        elif kind == "rot":
            length = value if value >= 0 else n + value
            require(length >= 0, f"negative run length n={n} shift={value}")
            letters.extend(["p"] * length)
        else:
            raise AssertionError(kind)
    return "".join(letters)


def eval_blocks(blocks):
    exceptions = start_exceptions()
    for kind, value in blocks:
        if kind == "let":
            exceptions = push_letter(exceptions, value)
        elif kind == "lets":
            for letter in value:
                exceptions = push_letter(exceptions, letter)
                if exceptions is None:
                    return {"status": "rank_drop"}
        elif kind == "rot":
            exceptions = rotate_exceptions(exceptions, value)
        else:
            raise AssertionError(kind)
        if exceptions is None:
            return {"status": "rank_drop"}
    target = target_exceptions()
    if exceptions == target:
        return {"status": "hit"}
    keys = set(exceptions) | set(target)
    mismatches = []
    for key in keys:
        got = exceptions.get(key, 1)
        want = target.get(key, 1)
        if got != want:
            mismatches.append((key, got, want))
    mismatches.sort(key=lambda item: (0 if item[0][0] == "C" else 1, item[0][1]))
    require(mismatches, "mismatch status without a mismatched coordinate")
    key, got, want = mismatches[0]
    coord = key[1] if key[0] == "C" else f"n{key[1]:+d}"
    return {"status": "mass_mismatch", "coord": coord, "got": got, "want": want}


def all_templates():
    rows = []
    for alpha in "pd":
        for beta in "pd":
            rows.append((None, alpha + beta, symbolic_word(None, alpha, beta)))
    for stall in (0, 1, "n-4", "n", "n+1", "n+2", "n+3"):
        for alpha in "pd":
            for beta in "pd":
                rows.append((stall, alpha + beta, symbolic_word(stall, alpha, beta)))
    return rows


def integer_stall(n, stall):
    if stall is None:
        return None
    if stall == "n-4":
        return n - 4
    if stall == "n":
        return n
    if stall == "n+1":
        return n + 1
    if stall == "n+2":
        return n + 2
    if stall == "n+3":
        return n + 3
    return stall


def classify_all_n():
    rows = []
    for stall, ab, blocks in all_templates():
        info = eval_blocks(blocks)
        rows.append({"stall": stall, "letters": ab, "status": info["status"],
                     "coord": info.get("coord"), "got": info.get("got"),
                     "want": info.get("want")})
    return rows


def cross_check(ns):
    from shortest_exit_fiber_replay import (
        enumerate_templates, mu0, mu_pre, push_mass, rank_of,
    )

    require(len(all_templates()) == 32, "expected 32 templates")
    affine_rows = {(row["stall"], row["letters"]): row for row in classify_all_n()}
    for n in ns:
        integer_rows = {
            (stall, ab): (word, info)
            for stall, ab, word, info in enumerate_templates(n)
        }
        for stall, ab, blocks in all_templates():
            expanded = expand_blocks(n, blocks)
            word, info = integer_rows[(integer_stall(n, stall), ab)]
            require(expanded == word, f"block expansion mismatch n={n} {stall} {ab}")
            affine = affine_rows[(stall, ab)]
            require(
                affine["status"] == info["status"],
                f"status mismatch n={n} {stall} {ab}: {affine} vs {info}",
            )
            if info["status"] == "mass_mismatch":
                coord = affine["coord"]
                if isinstance(coord, str) and coord.startswith("n"):
                    coord = n + int(coord[1:])
                require(
                    coord == info["coord"] and affine["got"] == info["got"]
                    and affine["want"] == info["want"],
                    f"mismatch witness differs n={n} {stall} {ab}: {affine} vs {info}",
                )
            mass = mu0(n)
            dropped = False
            for letter in expanded:
                mass = push_mass(n, letter, mass)
                if rank_of(mass) != rank_of(mu0(n)):
                    dropped = True
                    break
            if dropped:
                require(affine["status"] == "rank_drop", f"cross-check rank n={n}")
            elif mass == mu_pre(n):
                require(affine["status"] == "hit", f"cross-check hit n={n}")
    hits = [row for row in affine_rows.values() if row["status"] == "hit"]
    require(
        {(row["stall"], row["letters"]) for row in hits} == {(1, "pd"), ("n", "pd")},
        f"unexpected affine survivors: {hits}",
    )
    return classify_all_n()


def main():
    rows = cross_check((100, 101, 128, 199, 256))
    print("affine cross-check PASS")
    for row in rows:
        print(row)


if __name__ == "__main__":
    main()
