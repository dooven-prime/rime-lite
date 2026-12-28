"""Render the Paper XX carrier-support diagram and the scalar/matrix activity comparison."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys

import matplotlib

matplotlib.use("Agg")

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from sof_figure_utils import (  # noqa: E402
    BLUE,
    BLUE_DARK,
    GRAY_1,
    GRAY_2,
    GRAY_4,
    GREEN,
    ORANGE,
    RED,
    arrow,
    box,
    clean,
    save,
    setup,
    title,
)


HERE = Path(__file__).resolve().parent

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
XX_ACTIVITY = (9, 29, 43, 43, 43, 43, 43)
XIX_ACTIVITY = (9, 29, 53, 61, 65, 65, 65)


def carrier_survivor_gate() -> None:
    fig, ax = setup((13.8, 7.6))
    clean(ax)
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    title(
        ax,
        "Carrier Support Admits; the Survivor Test Decides",
        "Boolean support remains a candidate layer, not a routed-composition witness",
    )

    box(
        ax,
        0.34,
        0.73,
        0.32,
        0.12,
        "Declared routed product",
        r"$T_{i\leftarrow j}(\mathbf{g};\mathbf{k})$",
        edge=BLUE_DARK,
        fill="#eef5fa",
    )
    box(
        ax,
        0.34,
        0.52,
        0.32,
        0.12,
        "Endpoint carrier gate",
        r"$\operatorname{Supp}_B(i)\cap\operatorname{Supp}_B(j)$",
        edge=BLUE,
        fill="#f5f9fc",
    )
    arrow(ax, 0.50, 0.73, 0.50, 0.64, color=BLUE_DARK)

    box(
        ax,
        0.055,
        0.30,
        0.32,
        0.13,
        "Disjoint endpoint carriers",
        r"intersection $=\varnothing$",
        edge=RED,
        fill="#fbefed",
    )
    box(
        ax,
        0.625,
        0.30,
        0.32,
        0.13,
        "Common endpoint carriers",
        r"intersection $\ne\varnothing$",
        edge=ORANGE,
        fill="#fff6e8",
    )
    arrow(ax, 0.40, 0.52, 0.22, 0.43, color=RED)
    arrow(ax, 0.60, 0.52, 0.78, 0.43, color=ORANGE)

    box(
        ax,
        0.055,
        0.095,
        0.32,
        0.12,
        "Exact all-depth obstruction",
        r"$T=0$ at every finite depth",
        edge=RED,
        fill="#fbefed",
    )
    box(
        ax,
        0.625,
        0.095,
        0.32,
        0.12,
        "Exact carrier-local decision",
        r"survivor recursion / $\operatorname{im}B_r^{(b)}\subseteq\ker A_r^{(b)}$",
        edge=GREEN,
        fill="#eef8f1",
        body_size=9.0,
    )
    arrow(ax, 0.215, 0.30, 0.215, 0.215, color=RED)
    arrow(ax, 0.785, 0.30, 0.785, 0.215, color=GREEN)

    ax.text(
        0.50,
        0.025,
        "Carrier overlap is an admission condition, not a nonzero conclusion.",
        ha="center",
        va="bottom",
        fontsize=11,
        fontweight="bold",
        color=GRAY_2,
    )
    save(fig, str(HERE), "fig1_carrier_survivor_gate")


def _matmul(left, right):
    size = len(left)
    return [
        [sum(left[i][k] * right[k][j] for k in range(size)) for j in range(size)]
        for i in range(size)
    ]


def scalar_activity_counts(max_depth: int = 6) -> tuple[int, ...]:
    weights = [[Fraction(W3[i][j], 3) for j in range(9)] for i in range(9)]
    kernel = [
        [weights[i][j] / (18 * DIMS[i]) for j in range(9)]
        for i in range(9)
    ]
    power = [[Fraction(int(i == j)) for j in range(9)] for i in range(9)]
    counts = []
    for _ in range(max_depth + 1):
        counts.append(sum(power[i][j] > 0 for i in range(9) for j in range(9)))
        power = _matmul(power, kernel)
    return tuple(counts)


def scalar_matrix_activity() -> None:
    depths = list(range(7))
    scalar = scalar_activity_counts()
    if scalar != XIX_ACTIVITY:
        raise RuntimeError(f"unexpected scalar activity counts: {scalar}")
    if XX_ACTIVITY[0] != 9 or XX_ACTIVITY[1] != 29 or XX_ACTIVITY[2:] != (43, 43, 43, 43, 43):
        raise RuntimeError("unexpected matrix-valued activity profile")
    if scalar[-1] - XX_ACTIVITY[-1] != 22:
        raise RuntimeError("saturated scalar/matrix difference is not 22")

    fig, ax = setup((10.8, 6.4))
    ax.set_xlim(-0.15, 6.15)
    ax.set_ylim(0, 78)
    ax.set_xticks(depths)
    ax.set_xlabel("depth $d$")
    ax.set_ylabel("active ordered endpoint pairs")
    ax.plot(
        depths,
        scalar,
        color=BLUE,
        marker="o",
        linewidth=2.2,
        markersize=7,
        label="XIX scalar Markov activity",
    )
    ax.plot(
        depths,
        XX_ACTIVITY,
        color=GREEN,
        marker="o",
        linewidth=2.2,
        markersize=7,
        label="XX matrix-valued routing activity",
    )
    for depth, scalar_value, matrix_value in zip(depths, scalar, XX_ACTIVITY):
        if scalar_value == matrix_value:
            ax.text(
                depth,
                scalar_value + 2.1,
                str(scalar_value),
                ha="center",
                va="bottom",
                color=GRAY_1,
                fontsize=9,
            )
        else:
            ax.text(
                depth,
                scalar_value + 2.1,
                str(scalar_value),
                ha="center",
                va="bottom",
                color=BLUE,
                fontsize=9,
            )
            ax.text(
                depth,
                matrix_value - 3.4,
                str(matrix_value),
                ha="center",
                va="top",
                color=GREEN,
                fontsize=9,
            )
    ax.annotate(
        "",
        xy=(6.0, 65),
        xytext=(6.0, 43),
        arrowprops={"arrowstyle": "<->", "color": GRAY_1, "lw": 1.2},
    )
    ax.text(5.72, 54, "22", ha="right", va="center", color=GRAY_1, fontsize=11, fontweight="bold")
    ax.legend(frameon=False, loc="upper left")
    ax.grid(axis="y", color=GRAY_4, linewidth=0.8)
    ax.spines[["top", "right"]].set_visible(False)
    ax.set_title("Scalarization enlarges later-depth accessibility", fontsize=16, fontweight="bold", pad=12)
    fig.tight_layout()
    save(fig, str(HERE), "fig2_scalar_matrix_activity")


if __name__ == "__main__":
    carrier_survivor_gate()
    scalar_matrix_activity()
    print(f"Wrote Paper XX figures to {HERE}")
