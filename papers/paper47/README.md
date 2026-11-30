# Paper XLVII v1.1

**Fusion Elimination and Exact History-Cost Extrema on Stacked Rings**

- [Mathematical manuscript](Paper%20XLVII.md)
- [Reader PDF](paper47_arxiv.pdf)
- [Bibliography](references-v1.bib)
- [Independent source package and reproduction](../../experiments/paper47/README.md)
- [Theorem-to-source map](../../experiments/paper47/THEOREM_MAP.md)

For every \(n\ge3\), the global total history premium is
\(5\binom n2+K_n-n+2\). The delayed family attains it, and every observation
retaining a lower atom lies strictly below it. Section 9 closes the remaining
global comparison from [v1.0](https://github.com/dooven-prime/rime-lite/tree/paper47-v1.0/papers/paper47)
and gives the exact signed partition slack at any integer budget.

From the repository or standalone source-archive root:

```sh
python -B experiments/paper47/validation/build_reader.py
```

The builder uses the numbered-paper TeX pipeline with paper-local 22 mm
margins. Its fixed profile and build receipt are
in the experiment package. This is a local v1.1 release candidate; the v1.0
tag and external publication are unchanged.
