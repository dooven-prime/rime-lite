"""Render the Paper XXII re-rooting and stabilization diagrams."""

from __future__ import annotations

from pathlib import Path
import sys

import matplotlib

matplotlib.use("Agg")
from matplotlib.patches import FancyBboxPatch, Polygon

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from sof_figure_utils import (  # noqa: E402
    BLUE,
    BLUE_DARK,
    GRAY_1,
    GRAY_2,
    GREEN,
    ORANGE,
    RED,
    arrow,
    clean,
    save,
    setup,
)


HERE = Path(__file__).resolve().parent


def _cusp(ax, x, y, label, *, edge, fill, root=False) -> None:
    ax.scatter(
        [x],
        [y],
        s=620 if root else 520,
        facecolor=fill,
        edgecolor=edge,
        linewidth=1.8 if root else 1.4,
        zorder=3,
    )
    ax.text(x, y, label, ha="center", va="center", fontsize=11, zorder=4)


def _edge(ax, p, q, *, color=BLUE, lw=1.7) -> None:
    ax.plot([p[0], q[0]], [p[1], q[1]], color=color, lw=lw, zorder=2, solid_capstyle="round")


def _triangle(ax, pts, *, fill, edge) -> None:
    ax.add_patch(Polygon(pts, closed=True, facecolor=fill, edgecolor=edge, lw=1.6, zorder=1))


def _panel_box(ax, x, y, w, h, head, lines, *, edge, fill) -> None:
    ax.add_patch(
        FancyBboxPatch(
            (x, y),
            w,
            h,
            boxstyle="round,pad=0.008,rounding_size=0.016",
            linewidth=1.4,
            edgecolor=edge,
            facecolor=fill,
        )
    )
    ax.text(x + w / 2, y + h - 0.038, head, ha="center", va="top", fontsize=12, fontweight="bold", color=edge)
    ax.text(
        x + w / 2,
        y + 0.038,
        "\n".join(lines),
        ha="center",
        va="bottom",
        fontsize=11,
        color=GRAY_1,
        linespacing=1.28,
    )


def reroot_and_attach_leaf() -> None:
    fig, ax = setup((10.8, 4.0))
    clean(ax)
    ax.set_xlim(0, 1)
    ax.set_ylim(0.28, 1)

    ax.text(0.25, 0.955, "Same-level re-root", ha="center", va="center", fontsize=14, fontweight="bold", color=BLUE_DARK)
    ax.text(0.75, 0.955, "Attach-leaf growth", ha="center", va="center", fontsize=14, fontweight="bold", color=GREEN)

    before = {r"$\infty$": (0.145, 0.70), r"$-1$": (0.075, 0.50), r"$0$": (0.215, 0.50)}
    _triangle(ax, list(before.values()), fill="#eef5fa", edge=BLUE)
    for a, b in ((r"$\infty$", r"$-1$"), (r"$\infty$", r"$0$"), (r"$-1$", r"$0$")):
        _edge(ax, before[a], before[b])
    _cusp(ax, *before[r"$\infty$"], r"$\infty$", edge=ORANGE, fill="#fff6e8", root=True)
    _cusp(ax, *before[r"$-1$"], r"$-1$", edge=BLUE_DARK, fill="#eef5fa")
    _cusp(ax, *before[r"$0$"], r"$0$", edge=BLUE_DARK, fill="#eef5fa")
    ax.text(0.145, 0.415, r"$D=\{-1,0\}$", ha="center", va="center", fontsize=11, color=GRAY_1)

    arrow(ax, 0.255, 0.60, 0.305, 0.60, color=BLUE_DARK)
    ax.text(0.280, 0.655, r"$S$", ha="center", va="center", fontsize=12, color=BLUE_DARK)

    after = {r"$\infty$": (0.395, 0.70), r"$0$": (0.325, 0.50), r"$1$": (0.465, 0.50)}
    _triangle(ax, list(after.values()), fill="#eef5fa", edge=BLUE)
    for a, b in ((r"$\infty$", r"$0$"), (r"$\infty$", r"$1$"), (r"$0$", r"$1$")):
        _edge(ax, after[a], after[b])
    _cusp(ax, *after[r"$\infty$"], r"$\infty$", edge=ORANGE, fill="#fff6e8", root=True)
    _cusp(ax, *after[r"$0$"], r"$0$", edge=BLUE_DARK, fill="#eef5fa")
    _cusp(ax, *after[r"$1$"], r"$1$", edge=BLUE_DARK, fill="#eef5fa")
    ax.text(0.395, 0.415, r"$D=\{0,1\}$", ha="center", va="center", fontsize=11, color=GRAY_1)
    ax.text(
        0.25,
        0.355,
        "The same patch is transported.\nThe deficit stays 2.",
        ha="center",
        va="center",
        fontsize=11,
        color=GRAY_1,
    )

    edge_pts = {r"$\infty$": (0.630, 0.70), r"$0$": (0.630, 0.50)}
    _edge(ax, edge_pts[r"$\infty$"], edge_pts[r"$0$"], color=GREEN, lw=2.0)
    _cusp(ax, *edge_pts[r"$\infty$"], r"$\infty$", edge=ORANGE, fill="#fff6e8", root=True)
    _cusp(ax, *edge_pts[r"$0$"], r"$0$", edge=GREEN, fill="#eef8f1")
    ax.scatter([0.735], [0.50], s=520, facecolor="white", edgecolor=ORANGE, linewidth=1.3, zorder=3)
    ax.text(0.735, 0.50, r"$-1$", ha="center", va="center", fontsize=11, color=ORANGE, zorder=4)
    ax.text(0.735, 0.575, "missing pole", ha="center", va="center", fontsize=9.5, color=ORANGE)
    ax.text(0.630, 0.415, r"$D=\{0\}$", ha="center", va="center", fontsize=11, color=GRAY_1)

    arrow(ax, 0.785, 0.60, 0.830, 0.60, color=GREEN)
    ax.text(0.807, 0.655, r"$R$", ha="center", va="center", fontsize=12, color=GREEN)

    grown = {r"$\infty$": (0.910, 0.70), r"$-1$": (0.840, 0.50), r"$0$": (0.980, 0.50)}
    _triangle(ax, list(grown.values()), fill="#eef8f1", edge=GREEN)
    for a, b in ((r"$\infty$", r"$-1$"), (r"$\infty$", r"$0$"), (r"$-1$", r"$0$")):
        _edge(ax, grown[a], grown[b], color=GREEN)
    _cusp(ax, *grown[r"$\infty$"], r"$\infty$", edge=ORANGE, fill="#fff6e8", root=True)
    _cusp(ax, *grown[r"$-1$"], r"$-1$", edge=GREEN, fill="#eef8f1")
    _cusp(ax, *grown[r"$0$"], r"$0$", edge=GREEN, fill="#eef8f1")
    ax.text(0.910, 0.415, r"$D=\{-1,0\}$", ha="center", va="center", fontsize=11, color=GRAY_1)
    ax.text(
        0.75,
        0.355,
        "One exterior triangle is attached.\nThe deficit rises to 2.",
        ha="center",
        va="center",
        fontsize=11,
        color=GRAY_1,
    )

    save(fig, str(HERE), "fig1_reroot_attach_leaf")


def _state_box(ax, x, y, w, h) -> None:
    ax.add_patch(
        FancyBboxPatch(
            (x, y),
            w,
            h,
            boxstyle="round,pad=0.008,rounding_size=0.016",
            linewidth=1.4,
            edgecolor=BLUE,
            facecolor="#f7fbfe",
        )
    )


def _dot(ax, x, y, color) -> None:
    ax.scatter([x], [y], s=280, facecolor=color, edgecolor=color, zorder=3)


def old_and_new_stabilization() -> None:
    fig, ax = setup((10.8, 5.85))
    clean(ax)
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)

    ax.text(0.25, 0.955, "Cross-state collision", ha="center", va="center", fontsize=14, fontweight="bold", color=BLUE_DARK)
    ax.text(0.75, 0.955, "Internal collision", ha="center", va="center", fontsize=14, fontweight="bold", color=RED)

    _state_box(ax, 0.045, 0.70, 0.17, 0.15)
    _state_box(ax, 0.285, 0.70, 0.17, 0.15)
    _dot(ax, 0.090, 0.775, BLUE)
    _dot(ax, 0.170, 0.775, ORANGE)
    _dot(ax, 0.330, 0.775, ORANGE)
    _dot(ax, 0.410, 0.775, BLUE)
    ax.annotate("", xy=(0.250, 0.575), xytext=(0.170, 0.70), arrowprops=dict(arrowstyle="-", color=ORANGE, lw=1.4, ls=(0, (3, 2))))
    ax.annotate("", xy=(0.250, 0.575), xytext=(0.330, 0.70), arrowprops=dict(arrowstyle="-", color=ORANGE, lw=1.4, ls=(0, (3, 2))))
    _dot(ax, 0.250, 0.575, ORANGE)
    ax.text(0.250, 0.525, "Same reduced cusp", ha="center", va="center", fontsize=12, color=GRAY_1)
    ax.text(0.250, 0.480, "The two states may remain distinct.", ha="center", va="center", fontsize=11, color=GRAY_2)

    _state_box(ax, 0.575, 0.70, 0.35, 0.15)
    _dot(ax, 0.640, 0.775, BLUE)
    _dot(ax, 0.750, 0.775, ORANGE)
    _dot(ax, 0.860, 0.775, ORANGE)
    ax.annotate("", xy=(0.640, 0.575), xytext=(0.640, 0.70), arrowprops=dict(arrowstyle="-", color=BLUE, lw=1.4, ls=(0, (3, 2))))
    ax.annotate("", xy=(0.805, 0.575), xytext=(0.750, 0.70), arrowprops=dict(arrowstyle="-", color=ORANGE, lw=1.4, ls=(0, (3, 2))))
    ax.annotate("", xy=(0.805, 0.575), xytext=(0.860, 0.70), arrowprops=dict(arrowstyle="-", color=ORANGE, lw=1.4, ls=(0, (3, 2))))
    _dot(ax, 0.640, 0.575, BLUE)
    _dot(ax, 0.805, 0.575, ORANGE)
    ax.text(0.750, 0.525, "Cardinality loss", ha="center", va="center", fontsize=12, color=GRAY_1)
    ax.text(0.750, 0.480, "A retained state shrinks, or a frontier folds back.", ha="center", va="center", fontsize=11, color=GRAY_2)

    _panel_box(
        ax,
        0.045,
        0.07,
        0.43,
        0.33,
        "Old guard criterion",
        [
            "Whole guarded registry",
            r"$p>F_{2k+1}$ is sufficient",
            "Global collisions are excluded,",
            "including harmless ones.",
        ],
        edge=ORANGE,
        fill="#fff6e8",
    )
    _panel_box(
        ax,
        0.525,
        0.07,
        0.43,
        0.33,
        "New internal criterion",
        [
            r"Internal spectrum through $k+1$",
            r"$p\notin\mathscr{B}_k$ is exact",
            r"$p>F_{k+1}$ is sufficient",
            "Only state-internal collisions matter.",
        ],
        edge=GREEN,
        fill="#eef8f1",
    )
    save(fig, str(HERE), "fig2_old_new_stabilization")


if __name__ == "__main__":
    reroot_and_attach_leaf()
    old_and_new_stabilization()
    print(f"Wrote Paper XXII figures to {HERE}")
