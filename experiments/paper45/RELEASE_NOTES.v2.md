# Paper XLV v2.0: Exact Rank Radii and Near-Extremal Rigidity

This edition develops an exact extremal theory for the cost of realizing
a complete ordered fusion log together with a literal endpoint. It retains
the arbitrary-start realization, quadratic normal form, joint enumeration,
and all-right surplus and uniqueness theorems from v1.0.

## Mathematical Additions

1. **Exact endpoint cost.** The full-carrier endpoint has minimum length
   `E_n = 3n - 4`, with a unique shortest raw word. For the shifted all-right
   joint target the history-preserving cost is `R(n) = (3n - 4)(n + 1)/2`.
2. **Exact radius.** From the singleton seed, the global joint-object radius
   is `R(n)`. Its ratio to the endpoint-only cost is exactly `(n + 1)/2`.
3. **Rank-resolved extremal classification.** For `1 <= s < n`, the radius is
   `R(n) - s(s + 1)/2 + 1`; at full rank it is `n - 1`. Every rank has a
   unique maximizing log/endpoint pair.
4. **First three distance layers.** The numbers of joint objects at deficits
   `0`, `1`, and `2` from the global radius are exactly `1`, `2`, and `4`.
5. **Uniform near-extremal rigidity.** A bounded deficit forces a saturated
   history outside a bounded exceptional prefix. Reconstructing the
   canonical word from bounded-sum digits gives
   `A_{n,s}(k) * 2^(s(s-1)) <= 4^(k+1)` and
   `3 A_n(k) + 4 <= 3(k+1) + 4^(k+2)`, uniformly in the circle size.

The proof method is **cost budget -> structural rigidity -> finite encoding
-> uniform counting**. The maximizing objects, rather than shortest words
at every intermediate rank, are classified uniquely.

## Companion and Archives

- The v2 declaration and proof entry point is
  [FORMALIZATION_MAP.v2.md](FORMALIZATION_MAP.v2.md), with
  [claim-map.v2.json](claim-map.v2.json) as its machine-readable counterpart.
- The reader PDF and the reproducible source companion are separate Zenodo
  deliverables, with independent archive identities recorded by their
  repository release anchors.
- The source companion contains Lean sources, locked external dependencies,
  bounded controls, theorem correspondence and retained replay evidence.
  It excludes the reader PDFs, compiled project files and dependency caches.
- [Version 1.0](https://doi.org/10.5281/zenodo.24187197) remains fixed at
  [`paper45-v1.0`](https://github.com/dooven-prime/rime-lite/tree/paper45-v1.0).
  The v1 correspondence file is historical, not the v2 entry point.

Suggested candidate PR title:
`Paper XLV v2.0: Exact Rank Radii and Near-Extremal Rigidity`.
