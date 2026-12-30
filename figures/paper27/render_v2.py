"""Draw the two finite descent constructions for the v2 reading copy."""

from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, Rectangle


HERE = Path(__file__).resolve().parent
OUTPUT = HERE / "fig1_entry_relation_interface_v2.pdf"
ROW_Y = (0.68, 0.37, 0.06)
ROW_H = 0.21
ROW_W = 0.458


def draw_panel(ax, x, title, rows):
    ax.text(x, 0.965, title, va="top", fontsize=11.5, weight="bold", color="#182b3a")
    colors = (
        ("#f6f7f8", "#68737d"),
        ("#f0f6fa", "#285871"),
        ("#eef6f1", "#2b6248"),
    )
    for y, (heading, body), (fill, edge) in zip(ROW_Y, rows, colors, strict=True):
        ax.add_patch(Rectangle((x, y), ROW_W, ROW_H, facecolor=fill,
                               edgecolor=edge, linewidth=0.8))
        ax.text(x + 0.020, y + 0.155, heading, va="center",
                fontsize=10.5, weight="bold", color="#182b3a")
        ax.text(x + 0.020, y + 0.065, body, va="center",
                fontsize=9.4, color="#263644")
    middle = x + ROW_W / 2
    for upper, lower in zip(ROW_Y, ROW_Y[1:]):
        ax.add_patch(FancyArrowPatch((middle, upper - 0.008),
                                     (middle, lower + ROW_H + 0.008),
                                     arrowstyle="-|>", mutation_scale=10,
                                     color="#465663", linewidth=1.0))


def render():
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "mathtext.fontset": "dejavusans",
        "pdf.fonttype": 42,
    })
    fig = plt.figure(figsize=(6.6, 2.62))
    ax = fig.add_axes((0, 0, 1, 1))
    ax.set(xlim=(0, 1), ylim=(0, 1))
    ax.axis("off")
    draw_panel(ax, 0.014, r"$n=6$  Entry selection", (
        ("Reachable mass endpoint", "Rank four alone does not certify descent"),
        ("Intrinsic entry section", "Choose the entry from the rooted defect"),
        ("Descent classification", "1,700 Type I; 4 Type II only"),
    ))
    draw_panel(ax, 0.528, r"$n=7$  Completion relation", (
        ("Typed rank-four checkpoint", "35 contexts in the extremal carrier"),
        ("Source-addressed completions", "Keep tied words and their packet roles"),
        ("Low Transport and closure", "At most 27 units of maturity credit"),
    ))
    fig.savefig(OUTPUT, metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)


if __name__ == "__main__":
    render()
    print(f"Wrote {OUTPUT}")
