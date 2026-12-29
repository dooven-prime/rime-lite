"""Render Paper V figures from source-addressed exact and finite records."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DATA = ROOT / "experiments" / "paper5" / "results" / "figure_data.json"
CERTIFICATE = (
    ROOT / "experiments" / "paper5" / "results" / "rubik_depth_separation_certificate.json"
)
CERTIFICATE_SHA256 = "f72cb0700f97613e7b96ad3e01ce219101bee1449eecb1f929360e5ec346e6db"
EXACT_CERTIFICATE = (
    ROOT / "experiments/paper5/results/characteristic_zero_certificate.v3.json"
)

sys.path.insert(0, str(HERE.parent))
from style import save_figure  # noqa: E402


def _load() -> tuple[dict, dict]:
    data = json.loads(DATA.read_text(encoding="utf-8"))
    for source in data["provenance"]["sources"]:
        digest = hashlib.sha256((ROOT / source["path"]).read_bytes()).hexdigest()
        if digest != source["sha256"]:
            raise RuntimeError(f"stale figure data: {source['path']}")
    census = data["s4_low_order_census"]
    if (
        census["bracket_emergent_pairs"]
        + census["product_supported_r2_zero_pairs"]
        + census["unresolved_within_tested_order"]
        != census["r1_zero_pairs"]
    ):
        raise RuntimeError("inconsistent S4 low-order partition")
    digest = hashlib.sha256(CERTIFICATE.read_bytes()).hexdigest()
    if digest != CERTIFICATE_SHA256:
        raise RuntimeError("stale Rubik depth-separation certificate")
    certificate = json.loads(CERTIFICATE.read_text(encoding="utf-8"))
    summary = certificate["summary"]
    if summary["n_active_pairs"] != 43 or summary["n_lie_active_pairs"] != 12:
        raise RuntimeError("unexpected Rubik depth-separation summary")
    exact = json.loads(EXACT_CERTIFICATE.read_text(encoding="utf-8"))
    inputs = {
        "verifier_sha256": ROOT / "experiments/paper5/exact/characteristic_zero_replay.py",
        "source_script_sha256": ROOT / "experiments/paper5/exact/rubik_depth_separation_audit.py",
        "original_certificate_sha256": CERTIFICATE,
    }
    for field, path in inputs.items():
        if hashlib.sha256(path.read_bytes()).hexdigest() != exact[field]:
            raise RuntimeError(f"stale characteristic-zero input: {path.relative_to(ROOT)}")
    for pair, profile in exact["route_profiles_d0_to_d3"].items():
        if profile != certificate["pairs"][pair]["r"][:4]:
            raise RuntimeError(f"inconsistent characteristic-zero route profile: {pair}")
        for carrier, ranks in exact["carrier_profiles_d0_to_d3"][pair].items():
            if ranks != certificate["pairs"][pair]["carrier_block_ranks"][carrier][:4]:
                raise RuntimeError(f"inconsistent carrier profile: {pair}, {carrier}")
        if exact["lie_corner_profiles_d1_to_d7"][pair] != certificate["pairs"][pair]["lie_corner_filt"]:
            raise RuntimeError(f"inconsistent characteristic-zero Lie profile: {pair}")
    if (exact["route_total_dims"] != [9, 123, 378, 379]
            or exact["global_lie_dims_d1_to_d7"] != [6, 18, 53, 95, 117, 122, 122]):
        raise RuntimeError("unexpected characteristic-zero dimensions")
    return data, exact


def same_support_counterexample(data: dict) -> None:
    record = data["exact_counterexample"]
    x = np.array(record["x"])
    y0 = np.array(record["y_cancelling"])
    y1 = np.array(record["y_emergent"])

    fig = plt.figure(figsize=(11.4, 5.6))
    grid = fig.add_gridspec(2, 3, height_ratios=[1.0, 0.58], hspace=0.38, wspace=0.28)
    axes = [fig.add_subplot(grid[0, index]) for index in range(3)]
    matrices = [x, y0, y1]
    titles = [r"$X$", r"$Y_0=2X$", r"$Y_1$"]
    for ax, matrix, title in zip(axes, matrices, titles):
        ax.imshow(
            matrix != 0,
            cmap=matplotlib.colors.ListedColormap(["#f2f2f2", "#2b6f91"]),
            vmin=0,
            vmax=1,
        )
        for row in range(3):
            for col in range(3):
                ax.text(
                    col,
                    row,
                    str(matrix[row, col]),
                    ha="center",
                    va="center",
                    color="white" if matrix[row, col] else "#777777",
                    fontweight="bold",
                )
        ax.set_xticks(range(3), ["1", "2", "3"])
        ax.set_yticks(range(3), ["1", "2", "3"])
        ax.set_title(title, fontsize=14, fontweight="bold")
        ax.tick_params(length=0)

    ax = fig.add_subplot(grid[1, :])
    ax.axis("off")
    ax.text(
        0.18,
        0.62,
        r"$Y_0:\ 2-2=0$",
        ha="center",
        fontsize=16,
        color="#555555",
        fontweight="bold",
    )
    ax.text(0.18, 0.22, r"$Q_1[X,Y_0]Q_3=0$", ha="center", fontsize=12, color="#555555")
    ax.annotate(
        "",
        xy=(0.52, 0.45),
        xytext=(0.40, 0.45),
        arrowprops={"arrowstyle": "->", "linewidth": 1.8, "color": "#888888"},
    )
    ax.text(
        0.78,
        0.62,
        r"$Y_1:\ 3-2=1$",
        ha="center",
        fontsize=16,
        color="#b33b2e",
        fontweight="bold",
    )
    ax.text(0.78, 0.22, r"$Q_1[X,Y_1]Q_3\ne0$", ha="center", fontsize=12, color="#b33b2e")
    fig.suptitle(
        "Exact same-support commutator counterexample",
        fontsize=16,
        fontweight="bold",
    )
    save_figure(fig, HERE, "fig1_same_support_counterexample")


def low_order_partition(data: dict) -> None:
    census = data["s4_low_order_census"]
    labels = [
        "Direct",
        "Bracket-emergent",
        "Cancellation",
        "No order-two support",
    ]
    values = [
        census["direct_r1_pairs"],
        census["bracket_emergent_pairs"],
        census["product_supported_r2_zero_pairs"],
        census["unresolved_within_tested_order"],
    ]
    colors = ["#2b6f91", "#2b7a78", "#d39b17", "#b9c0c5"]

    fig, ax = plt.subplots(figsize=(9.4, 2.9))
    positions = np.arange(len(labels))
    ax.barh(positions, values, color=colors, height=0.63, edgecolor="white", zorder=3)
    for position, value in zip(positions, values):
        ax.text(value + 1.1, position, str(value), va="center", fontsize=15, fontweight="bold")
    ax.set_yticks(positions, labels, fontsize=15)
    ax.invert_yaxis()
    ax.set_xlim(0, 86)
    ax.set_xticks([0, 20, 40, 60, 80])
    ax.tick_params(axis="x", labelsize=13)
    ax.tick_params(axis="y", length=0, pad=8)
    ax.set_xlabel("Ordered off-diagonal pairs", fontsize=14)
    ax.set_title(
        r"Numerical $S_4$ channel census",
        fontsize=16,
        fontweight="bold",
        pad=10,
    )
    ax.grid(axis="x", color="#eeeeee", linewidth=0.8, zorder=0)
    ax.spines[["top", "right", "left"]].set_visible(False)
    fig.tight_layout()
    save_figure(fig, HERE, "fig2_low_order_channel_separation")


def rubik_three_layer(certificate: dict) -> None:
    active = [ranks for ranks in certificate["route_profiles_d0_to_d3"].values() if ranks[-1]]
    activation = [next(index for index, rank in enumerate(ranks) if rank) for ranks in active]
    saturation = [ranks.index(ranks[-1]) for ranks in active]
    pair = certificate["route_profiles_d0_to_d3"]["S4<-S4"]
    carriers = certificate["carrier_profiles_d0_to_d3"]["S4<-S4"]
    depths = np.arange(4)
    global_lie = certificate["global_lie_dims_d1_to_d7"]
    completion = [max(activation), max(saturation), global_lie.index(global_lie[-1]) + 1]
    if completion != [2, 3, 6]:
        raise RuntimeError("unexpected global completion depths")
    lie_depths = [3, 4, 5]
    lie_counts = [
        sum(1 for ranks in certificate["lie_corner_profiles_d1_to_d7"].values()
            if ranks[-1] and ranks.index(ranks[-1]) + 1 == depth)
        for depth in lie_depths
    ]

    fig, axes = plt.subplots(1, 3, figsize=(11.2, 3.3), gridspec_kw={"width_ratios": [1.05, 1.15, 1.0]})

    ax = axes[0]
    positions = np.arange(3)
    ax.barh(positions, completion, color=["#2b6f91", "#c7473a", "#17725f"], height=0.52, zorder=3)
    for position, value in zip(positions, completion):
        ax.text(value + 0.13, position, str(value), va="center", fontsize=15, fontweight="bold")
    ax.set_yticks(positions, ["Endpoint\nactivation", "Routed\nspan", "Global Lie\nalgebra"], fontsize=13)
    ax.invert_yaxis()
    ax.set_xlim(0, 7)
    ax.set_xticks([0, 2, 3, 6])
    ax.set_xlabel("Sharp depth", fontsize=14)
    ax.set_title("(a) Global completion", fontsize=14, fontweight="bold", pad=10)
    ax.spines[["top", "right", "left"]].set_visible(False)
    ax.tick_params(axis="y", length=0)
    ax.grid(axis="x", color="#eeeeee", linewidth=0.8, zorder=0)

    ax = axes[1]
    if carriers["ep"] != carriers["co"]:
        raise RuntimeError("S4<-S4 carrier blocks diverged")
    carrier_sum = np.asarray(carriers["ep"]) + np.asarray(carriers["co"])
    ax.plot(depths, pair, marker="o", color="#2b6f91", linewidth=2.0, label="Joint span")
    ax.plot(
        depths,
        carrier_sum,
        marker="D",
        markerfacecolor="none",
        color="#c7473a",
        linewidth=1.8,
        linestyle="--",
        label="Carrier sum",
    )
    ax.annotate(r"$7<4+4$", xy=(2, 7.5), xytext=(0.6, 9.0), fontsize=14,
                arrowprops={"arrowstyle": "->", "linewidth": 0.9, "color": "#666666"})
    ax.set_xticks(depths)
    ax.set_yticks([0, 4, 7, 8])
    ax.set_xlabel("Routed depth", fontsize=14)
    ax.set_ylabel("Dimension", fontsize=14, labelpad=2)
    ax.set_ylim(0, 10)
    ax.set_title(r"(b) $S_4\leftarrow S_4$ lag", fontsize=14, fontweight="bold", pad=10)
    ax.legend(frameon=False, loc="lower right", fontsize=12)
    ax.spines[["top", "right"]].set_visible(False)
    ax.grid(axis="y", color="#eeeeee", linewidth=0.8)

    ax = axes[2]
    ax.bar(lie_depths, lie_counts, color="#17725f", width=0.62, edgecolor="white")
    for depth, value in zip(lie_depths, lie_counts):
        ax.text(depth, value + 0.15, str(value), ha="center", fontsize=15, fontweight="bold")
    ax.axhline(0, color="#888888", linewidth=0.8)
    ax.set_xticks(lie_depths, [str(d) for d in lie_depths])
    ax.set_xlabel(r"$d_{\mathrm{Lie}}$", fontsize=14)
    ax.set_ylabel("Lie-active corners", fontsize=14, labelpad=2)
    ax.set_ylim(0, 7.5)
    ax.set_yticks([0, 2, 4, 6])
    ax.set_title("(c) Corner saturation", fontsize=14, fontweight="bold", pad=10)
    ax.spines[["top", "right"]].set_visible(False)
    ax.grid(axis="y", color="#eeeeee", linewidth=0.8)

    for ax in axes:
        ax.tick_params(axis="x", labelsize=13)
        ax.tick_params(axis="y", labelsize=13)
    fig.tight_layout(w_pad=1.0)
    save_figure(fig, HERE, "fig3_rubik_three_layer_depth")


def main() -> None:
    data, certificate = _load()
    same_support_counterexample(data)
    low_order_partition(data)
    rubik_three_layer(certificate)
    print(f"Rendered three Paper V figures from {DATA.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
