"""Plot the exact reset thresholds and pair means of Theorems 4.2 and 5.1."""

from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


def main():
    n = range(3, 17)
    cerny_mean = [(2 * i**3 - 3 * i**2 + i % 2) // 2 for i in n]
    rare_mean = [2**i - 2 for i in n]
    cerny_reset = [(i - 1)**2 for i in n]
    rare_reset = [i - 1 for i in n]
    if not (rare_mean[6] < cerny_mean[6] and
            all(r > c for r, c in zip(rare_mean[7:], cerny_mean[7:]))):
        raise ValueError("the plotted means do not match the caption's transition at n=10")

    blue, orange = "#205d83", "#a75215"
    fig, ax = plt.subplots(figsize=(7.1, 3.3), layout="constrained")
    ax.plot(n, cerny_mean, "-o", color=blue, label=r"$C_n$: pair mean $H_2$")
    ax.plot(n, rare_mean, "-s", color=orange, label=r"$R_n$: pair mean $H_2$")
    ax.plot(n, cerny_reset, "--o", color=blue, markerfacecolor="white",
            label=r"$C_n$: reset threshold $rt$")
    ax.plot(n, rare_reset, "--s", color=orange, markerfacecolor="white",
            label=r"$R_n$: reset threshold $rt$")
    for line in ax.lines:
        line.set_linewidth(1.6)
        line.set_markersize(4)
    ax.set(
        xlim=(2.65, 16.35), ylim=(1.5, 1.1e5), yscale="log",
        xlabel=r"State count $n$", ylabel="Letters (log scale)",
        xticks=[3, 6, 9, 12, 15, 16],
    )
    ax.set_axisbelow(True)
    ax.grid(axis="y", color="#dbe0e3", linewidth=0.7)
    ax.spines[["top", "right"]].set_visible(False)
    ax.legend(loc="upper left", ncols=2, frameon=False, fontsize=9)
    figure = Path(__file__).resolve().parents[3] / "figures/paper26/v2/fig1_scale_comparison.pdf"
    figure.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(figure, metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)
    print(figure)


if __name__ == "__main__":
    main()
