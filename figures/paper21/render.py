"""Render the Paper XXI route-survival and rational-tree diagrams."""

from __future__ import annotations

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
    GREEN,
    ORANGE,
    arrow,
    box,
    clean,
    save,
    setup,
    title,
)


HERE = Path(__file__).resolve().parent
NODE_DIAMETER_PT = 24


def prefix_pole_semantics() -> None:
    fig, ax = setup((9.6, 3.45))
    clean(ax)
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    box(
        ax,
        0.16,
        0.58,
        0.68,
        0.31,
        r"Prefix-pole constraints for route $(w,s)$",
        r"$s_k=0$: require $x=z_k$;   $s_k=1$: exclude $x=z_k$",
        edge=BLUE_DARK,
        fill="#eef5fa",
        body_size=12,
    )
    box(
        ax,
        0.025,
        0.10,
        0.44,
        0.30,
        "Fixed field: finite automaton",
        "Rational survivor series",
        edge=GREEN,
        fill="#eef8f1",
        body_size=12,
    )
    box(
        ax,
        0.535,
        0.10,
        0.44,
        0.30,
        "Fixed depth: generic agreement",
        r"$p\notin E_d$ and $q+1>c_{\max}(d)$",
        edge=ORANGE,
        fill="#fff6e8",
        body_size=12,
    )
    arrow(ax, 0.37, 0.58, 0.245, 0.40, color=GREEN)
    arrow(ax, 0.63, 0.58, 0.755, 0.40, color=ORANGE)
    save(fig, str(HERE), "fig1_prefix_pole_semantics")


def _node(ax, x, y, label, *, edge, fill) -> None:
    ax.scatter(x, y, s=NODE_DIAMETER_PT**2, facecolor=fill, edgecolor=edge, linewidth=1.5, zorder=3)
    ax.text(x, y, label, ha="center", va="center", fontsize=13, zorder=4)


def _edge(ax, p, q, *, color, lw=1.8, ls="-", rad=0.0) -> None:
    ax.annotate(
        "",
        xy=q,
        xytext=p,
        arrowprops=dict(
            arrowstyle="-",
            color=color,
            lw=lw,
            ls=ls,
            connectionstyle=f"arc3,rad={rad}",
            shrinkA=NODE_DIAMETER_PT / 2,
            shrinkB=NODE_DIAMETER_PT / 2,
        ),
        zorder=2,
    )


def rational_triangle_tree() -> None:
    fig, ax = setup((10.6, 5.6))
    clean(ax)
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    title(ax, "The Rational Triangle Tree")

    core_fill = "#eef5fa"
    tree_fill = "#eef8f1"
    nodes = {
        r"$\infty$": (0.145, 0.775),
        r"$0$": (0.325, 0.775),
        r"$-1$": (0.235, 0.655),
        r"$1$": (0.235, 0.535),
        r"$-2$": (0.125, 0.415),
        r"$-\frac{1}{2}$": (0.345, 0.415),
        r"$\frac{1}{2}$": (0.125, 0.295),
        r"$2$": (0.345, 0.295),
        r"$-3$": (0.055, 0.175),
        r"$-\frac{2}{3}$": (0.195, 0.175),
        r"$-\frac{1}{3}$": (0.275, 0.175),
        r"$-\frac{3}{2}$": (0.415, 0.175),
    }
    core = {r"$\infty$", r"$0$", r"$-1$"}

    ru_edges = [
        (r"$\infty$", r"$0$"),
        (r"$\infty$", r"$-1$"),
        (r"$0$", r"$-1$"),
        (r"$1$", r"$-2$"),
        (r"$1$", r"$-\frac{1}{2}$"),
        (r"$-2$", r"$-\frac{1}{2}$"),
        (r"$\frac{1}{2}$", r"$-3$"),
        (r"$\frac{1}{2}$", r"$-\frac{2}{3}$"),
        (r"$-3$", r"$-\frac{2}{3}$"),
        (r"$2$", r"$-\frac{1}{3}$"),
        (r"$2$", r"$-\frac{3}{2}$"),
        (r"$-\frac{1}{3}$", r"$-\frac{3}{2}$"),
    ]
    s_edges = [
        (r"$-1$", r"$1$"),
        (r"$-2$", r"$\frac{1}{2}$"),
        (r"$-\frac{1}{2}$", r"$2$"),
    ]
    for a, b in ru_edges:
        _edge(ax, nodes[a], nodes[b], color=BLUE, lw=1.7)
    _edge(ax, nodes[r"$\infty$"], nodes[r"$0$"], color=ORANGE, lw=2.4, rad=-0.28)
    for a, b in s_edges:
        _edge(ax, nodes[a], nodes[b], color=ORANGE, lw=2.4)
    for x, y in (
        nodes[r"$-3$"],
        nodes[r"$-\frac{2}{3}$"],
        nodes[r"$-\frac{1}{3}$"],
        nodes[r"$-\frac{3}{2}$"],
    ):
        ax.plot([x, x], [y - 0.030, y - 0.067], color=ORANGE, lw=1.6, ls=(0, (2.2, 1.6)), zorder=1)

    for label, (x, y) in nodes.items():
        if label in core:
            _node(ax, x, y, label, edge=BLUE_DARK, fill=core_fill)
        else:
            _node(ax, x, y, label, edge=GREEN, fill=tree_fill)

    ax.text(0.235, 0.855, "Core triangle", ha="center", va="center", fontsize=12, color=BLUE_DARK)
    ax.text(0.295, 0.595, r"Parent edge $S$", ha="left", va="center", fontsize=11.5, color=ORANGE)

    ax.plot([0.055, 0.085], [0.078, 0.078], color=BLUE, lw=2.0)
    ax.text(0.095, 0.078, r"$R,U$ triangle", ha="left", va="center", fontsize=11.5, color=GRAY_1)
    ax.plot([0.285, 0.315], [0.078, 0.078], color=ORANGE, lw=2.4)
    ax.text(0.325, 0.078, r"$S$ edge", ha="left", va="center", fontsize=11.5, color=GRAY_1)

    box(
        ax,
        0.545,
        0.675,
        0.415,
        0.155,
        r"Return series $R(z)$",
        r"Walks from $\infty$ back to $\infty$",
        edge=BLUE_DARK,
        fill="#eef5fa",
        body_size=12,
    )
    box(
        ax,
        0.545,
        0.458,
        0.415,
        0.155,
        r"Subtree returns $H(z)$",
        r"Returns to $1$ without its parent edge",
        edge=GREEN,
        fill="#eef8f1",
        body_size=12,
    )
    box(
        ax,
        0.545,
        0.241,
        0.415,
        0.155,
        r"Excursion from $-1$",
        r"Enter, return, exit: $z^2 H(z)$",
        edge=ORANGE,
        fill="#fff6e8",
        body_size=12,
    )
    ax.text(
        0.75,
        0.115,
        "Dashed edges continue to the next triangles.",
        ha="center",
        va="center",
        fontsize=10.5,
        color=GRAY_2,
    )
    save(fig, str(HERE), "fig2_rational_triangle_tree")


if __name__ == "__main__":
    prefix_pole_semantics()
    rational_triangle_tree()
    print(f"Wrote Paper XXI figures to {HERE}")
