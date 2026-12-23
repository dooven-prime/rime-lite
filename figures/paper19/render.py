"""Render the Paper XIX spectral-aggregation and Gram-defect figure."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyArrowPatch, FancyBboxPatch, Rectangle


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CHECK = ROOT / "experiments" / "paper19" / "validation" / "verify_markov.py"

sys.path.insert(0, str(HERE.parent))
from style import save_figure  # noqa: E402


# Same exact 3W integers as experiments/paper19/validation/verify_markov.py.
W3 = [
    [1080, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 88, 0, 0, 8, 12, 0, 0, 0],
    [0, 0, 1404, 0, 0, 234, 468, 0, 0],
    [0, 0, 0, 936, 0, 432, 0, 0, 36],
    [0, 8, 0, 0, 22, 24, 0, 0, 0],
    [0, 12, 234, 432, 24, 936, 468, 0, 0],
    [0, 0, 468, 0, 0, 468, 2034, 0, 594],
    [0, 0, 0, 0, 0, 0, 0, 144, 288],
    [0, 0, 0, 36, 0, 0, 594, 288, 540],
]
DIMS = [20, 2, 39, 26, 1, 39, 66, 8, 27]
Q = [Fraction(x, 6) for x in (6, 5, 5, 3, 2, 3, 4, 0, 2)]
H = [Fraction(x, 3) for x in (3, 3, 2, 3, 3, 2, 1, 3, 1)]
LAYER_EIGENVALUES = {
    1: r"$1$",
    2: r"$8/9$",
    3: r"$7/9$",
    4: r"$2/3$",
    5: r"$5/9$",
    6: r"$1/3$",
}
SECTOR_COLORS = {
    1: "#244f73",
    2: "#158f80",
    3: "#3a8ec1",
    4: "#2c9b63",
    5: "#c7473a",
    6: "#a83b32",
    7: "#e37b20",
    8: "#e79a16",
    9: "#c96516",
}
HIDDEN = {(5, 6), (6, 7), (8, 9)}
INK = "#203746"
MUTED = "#5b6b75"
EDGE = "#6d7c86"
HIDDEN_COLOR = "#c45c12"
COARSE = "#1f6f78"
HIDDEN_FILL = "#f4e6d4"
COARSE_FILL = "#e7f2f3"


def _weight(i: int, j: int) -> Fraction:
    return Fraction(W3[i - 1][j - 1], 3)


def _lambda(sector: int, alpha: Fraction) -> Fraction:
    return alpha * Q[sector - 1] + (1 - alpha) * H[sector - 1]


def _edges() -> list[tuple[int, int, Fraction]]:
    edges = []
    for i in range(1, 10):
        for j in range(i + 1, 10):
            weight = _weight(i, j)
            if weight:
                edges.append((i, j, weight))
    return edges


def _load() -> dict:
    source = CHECK.read_text(encoding="utf-8")
    if "W3 = [[1080,0,0,0,0,0,0,0,0]" not in source.replace(" ", ""):
        compact = "".join(source.split())
        if "W3=[[1080,0,0,0,0,0,0,0,0]" not in compact:
            raise RuntimeError("Paper XIX exact-control matrix is missing from verify_markov.py")

    edges = _edges()
    if len(edges) != 10:
        raise RuntimeError(f"expected ten direct edges, found {len(edges)}")

    alpha = Fraction(2, 3)
    hidden = tuple(
        (i, j)
        for i, j, _ in edges
        if _lambda(i, alpha) == _lambda(j, alpha)
    )
    if hidden != ((5, 6), (6, 7), (8, 9)):
        raise RuntimeError(f"unexpected hidden edges at 2/3: {hidden}")

    hidden_directed = 2 * sum(_weight(i, j) for i, j in hidden)
    total = sum(_weight(i, j) for i in range(1, 10) for j in range(1, 10))
    if hidden_directed != 520 or total != 4104:
        raise RuntimeError("hidden or total Frobenius mass differs from the manuscript")
    if [_lambda(i, alpha) for i in range(1, 10)] != [
        Fraction(1),
        Fraction(8, 9),
        Fraction(7, 9),
        Fraction(2, 3),
        Fraction(5, 9),
        Fraction(5, 9),
        Fraction(5, 9),
        Fraction(1, 3),
        Fraction(1, 3),
    ]:
        raise RuntimeError("canonical layer eigenvalues differ from Table 3.1")
    if sum(DIMS) != 228:
        raise RuntimeError("sector dimensions do not sum to 228")
    return {
        "edges": edges,
        "hidden": hidden,
        "hidden_directed": hidden_directed,
        "total": total,
    }


def _weight_label(weight: Fraction) -> str:
    if weight.denominator == 1:
        return str(weight.numerator)
    return rf"${weight.numerator}/{weight.denominator}$"


def _node(ax, x: float, y: float, sector: int) -> None:
    ax.add_patch(
        Circle(
            (x, y),
            0.34,
            facecolor=SECTOR_COLORS[sector],
            edgecolor="white",
            linewidth=1.1,
            zorder=5,
        )
    )
    ax.text(
        x,
        y,
        f"S{sector}",
        ha="center",
        va="center",
        color="white",
        fontsize=8.5,
        fontweight="bold",
        zorder=6,
    )


def _edge(ax, p, q, *, hidden: bool, rad: float = 0.0) -> None:
    ax.add_patch(
        FancyArrowPatch(
            p,
            q,
            arrowstyle="-",
            mutation_scale=8,
            linewidth=2.15 if hidden else 1.25,
            linestyle=(0, (4.0, 2.2)) if hidden else "solid",
            color=HIDDEN_COLOR if hidden else EDGE,
            connectionstyle=f"arc3,rad={rad}",
            shrinkA=11,
            shrinkB=11,
            zorder=3 if hidden else 2,
        )
    )


def _polyline(ax, points: list[tuple[float, float]]) -> None:
    xs, ys = zip(*points)
    ax.plot(xs, ys, color=EDGE, lw=1.25, solid_capstyle="round", zorder=2)


def _panel_a(ax, data: dict) -> None:
    ax.set_xlim(0.0, 10.4)
    ax.set_ylim(0.05, 10.55)
    ax.axis("off")
    ax.set_title(
        r"(a)  Fine transport and collision quotient",
        loc="left",
        fontsize=12,
        fontweight="bold",
        color=INK,
        pad=8,
    )

    positions = {
        1: (3.15, 9.42),
        2: (5.55, 8.08),
        3: (3.35, 6.72),
        4: (5.75, 5.36),
        5: (2.45, 3.38),
        6: (4.45, 3.38),
        7: (6.45, 3.38),
        8: (3.45, 1.38),
        9: (5.55, 1.38),
    }
    layer_y = {1: 9.42, 2: 8.08, 3: 6.72, 4: 5.36, 5: 3.38, 6: 1.38}

    ax.add_patch(
        FancyBboxPatch(
            (1.48, 2.64),
            5.95,
            1.50,
            boxstyle="round,pad=0.08,rounding_size=0.18",
            facecolor="#eef6f4",
            edgecolor="#17725f",
            linewidth=1.15,
            linestyle=(0, (4.0, 2.0)),
            zorder=1,
        )
    )
    ax.add_patch(
        FancyBboxPatch(
            (2.48, 0.64),
            4.05,
            1.50,
            boxstyle="round,pad=0.08,rounding_size=0.18",
            facecolor="#f8efe4",
            edgecolor="#c45c12",
            linewidth=1.15,
            linestyle=(0, (4.0, 2.0)),
            zorder=1,
        )
    )

    for layer, y in layer_y.items():
        ax.text(
            0.16,
            y,
            rf"$L_{layer}$  {LAYER_EIGENVALUES[layer]}",
            ha="left",
            va="center",
            fontsize=8.4,
            color=INK,
        )

    rads = {
        (2, 5): 0.18,
        (2, 6): -0.08,
        (3, 6): 0.10,
        (3, 7): -0.16,
        (4, 6): 0.12,
        (5, 6): 0.0,
        (6, 7): 0.0,
        (7, 9): 0.08,
        (8, 9): 0.0,
    }
    for i, j, weight in data["edges"]:
        hidden = (i, j) in HIDDEN
        if (i, j) == (4, 9):
            _polyline(
                ax,
                [
                    (positions[4][0] + 0.34, positions[4][1]),
                    (8.55, positions[4][1]),
                    (8.55, positions[9][1]),
                    (positions[9][0] + 0.34, positions[9][1]),
                ],
            )
        else:
            _edge(ax, positions[i], positions[j], hidden=hidden, rad=rads[(i, j)])
        if hidden:
            x = (positions[i][0] + positions[j][0]) / 2
            y = positions[i][1] + 0.50
            ax.text(
                x,
                y,
                _weight_label(weight),
                ha="center",
                va="center",
                fontsize=8.2,
                color=HIDDEN_COLOR,
                fontweight="bold",
                zorder=7,
                bbox={"facecolor": "white", "edgecolor": "none", "pad": 0.4},
            )

    for sector, point in positions.items():
        _node(ax, *point, sector)

    ax.plot([7.35, 7.95], [9.92, 9.92], color=EDGE, lw=1.25, solid_capstyle="round")
    ax.text(8.08, 9.92, "inter-layer transport", ha="left", va="center", fontsize=7.6, color=INK)
    ax.plot(
        [7.35, 7.95],
        [9.46, 9.46],
        color=HIDDEN_COLOR,
        lw=2.15,
        linestyle=(0, (4.0, 2.2)),
        solid_capstyle="round",
    )
    ax.text(
        8.08,
        9.46,
        r"internalized at $\alpha=2/3$",
        ha="left",
        va="center",
        fontsize=7.6,
        color=INK,
    )
    ax.text(
        0.16,
        0.18,
        r"Directed hidden mass $2(8+156+96)=520$; total mass remains $4104$.",
        ha="left",
        va="center",
        fontsize=7.8,
        color=INK,
    )


def _box(ax, x, y, w, h, facecolor, edgecolor) -> None:
    ax.add_patch(
        FancyBboxPatch(
            (x, y),
            w,
            h,
            boxstyle="round,pad=0.04,rounding_size=0.12",
            facecolor=facecolor,
            edgecolor=edgecolor,
            linewidth=1.15,
            zorder=1,
        )
    )


def _arrow(ax, start, end, color, *, rad: float = 0.0) -> None:
    ax.add_patch(
        FancyArrowPatch(
            start,
            end,
            arrowstyle="-|>",
            mutation_scale=11,
            linewidth=1.45,
            color=color,
            connectionstyle=f"arc3,rad={rad}",
            shrinkA=2,
            shrinkB=2,
            zorder=4,
        )
    )


def _panel_b(ax) -> None:
    ax.set_xlim(0.0, 10.4)
    ax.set_ylim(0.05, 10.55)
    ax.axis("off")
    ax.set_title(
        r"(b)  Intertwining residual and Gram defect",
        loc="left",
        fontsize=12,
        fontweight="bold",
        color=INK,
        pad=8,
    )

    _box(ax, 0.28, 4.18, 4.55, 5.52, COARSE_FILL, COARSE)
    _box(ax, 6.55, 4.18, 3.52, 5.52, HIDDEN_FILL, HIDDEN_COLOR)
    ax.text(0.48, 9.32, r"Coarse subspace  $\mathrm{im}\,J$", fontsize=9.0, color=COARSE, fontweight="bold")
    ax.text(0.48, 8.94, r"dimension $6$", fontsize=7.5, color=MUTED)
    ax.text(6.75, 9.32, r"Hidden subspace  $\ker P$", fontsize=9.0, color=HIDDEN_COLOR, fontweight="bold")
    ax.text(6.75, 8.94, r"dimension $3$", fontsize=7.5, color=MUTED)

    points = {
        "Jf": (1.45, 7.85),
        "KJf": (5.68, 6.55),
        "PKJ": (2.35, 5.15),
        "Ef": (8.28, 6.55),
    }
    ax.scatter(*points["Jf"], s=46, color=COARSE, zorder=5)
    ax.scatter(*points["KJf"], s=52, color=INK, zorder=5)
    ax.scatter(*points["PKJ"], s=46, color=COARSE, zorder=5)
    ax.scatter(*points["Ef"], s=46, color=HIDDEN_COLOR, zorder=5)

    ax.text(1.45, 8.22, r"$J\bar f$", ha="center", va="bottom", fontsize=10, color=INK)
    ax.text(5.68, 6.92, r"$KJ\bar f$", ha="center", va="bottom", fontsize=10, color=INK)
    ax.text(2.35, 4.78, r"$PKJ\bar f=J\overline{K}\bar f$", ha="center", va="top", fontsize=8.6, color=INK)
    ax.text(8.28, 6.92, r"$E\bar f$", ha="center", va="bottom", fontsize=10, color=INK)
    ax.text(8.28, 6.18, r"$(I-P)KJ\bar f$", ha="center", va="top", fontsize=8.0, color=INK)

    _arrow(ax, (1.72, 7.68), (5.38, 6.68), INK)
    ax.text(3.55, 7.48, r"$K$", fontsize=10, color=INK)
    _arrow(ax, (5.48, 6.32), (2.68, 5.32), COARSE, rad=-0.12)
    ax.text(4.15, 5.55, r"$P$", fontsize=10, color=COARSE)
    _arrow(ax, (5.98, 6.55), (7.92, 6.55), HIDDEN_COLOR)
    ax.text(6.95, 6.78, r"$I-P$", fontsize=9.0, color=HIDDEN_COLOR, ha="center")

    ax.text(
        5.18,
        3.82,
        r"$KJ\bar f$ leaves $\mathrm{im}\,J$ unless the quotient is strongly lumpable.",
        ha="center",
        va="center",
        fontsize=7.5,
        color=MUTED,
    )

    ax.add_patch(
        Rectangle(
            (0.28, 0.38),
            9.79,
            3.18,
            facecolor="#f7f5f2",
            edgecolor="#d5d0c8",
            linewidth=1.0,
            zorder=1,
        )
    )
    ax.text(
        5.18,
        2.82,
        r"$R K^{2} J-\overline{K}^{2}=E^{*}E\succeq 0$",
        ha="center",
        va="center",
        fontsize=13,
        color=INK,
    )
    ax.text(
        5.18,
        2.12,
        r"The two-step defect is the Gram operator of the residual.",
        ha="center",
        va="center",
        fontsize=8.2,
        color=INK,
    )
    ax.text(
        5.18,
        1.48,
        r"It vanishes if and only if $E=0$.  In the Rubik instance, $\mathrm{rank}\,E=3=9-6$.",
        ha="center",
        va="center",
        fontsize=8.2,
        color=INK,
    )
    ax.text(
        5.18,
        0.88,
        r"$\mathrm{im}\,E=\ker P$, so every hidden direction is reached after one fine step.",
        ha="center",
        va="center",
        fontsize=7.6,
        color=MUTED,
    )


def render(data: dict) -> None:
    fig, axes = plt.subplots(1, 2, figsize=(11.6, 6.35), gridspec_kw={"wspace": 0.08})
    fig.patch.set_facecolor("white")
    _panel_a(axes[0], data)
    _panel_b(axes[1])
    fig.suptitle(
        "Spectral aggregation and the intertwining Gram defect",
        fontsize=14.5,
        fontweight="bold",
        color=INK,
        y=0.98,
    )
    save_figure(fig, HERE, "fig1_spectral_aggregation_gram_defect")


def main() -> None:
    data = _load()
    render(data)
    print(f"Rendered Paper XIX Figure 1 from {CHECK.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
