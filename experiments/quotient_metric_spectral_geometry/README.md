# Quotient Metric and Spectral Geometry: Public Sources

Three independent, unnumbered manuscripts share marked finite-group
translations, but use different observations and prove different results.
None is presented here as a journal submission. Numbered Papers I--XLVII
and their release identities are unchanged.

| Work | Reading copy | Proof identity |
| --- | --- | --- |
| QMSG-1: kernel systoles, moments and lift costs | [Manuscript and PDF](../../papers/unnumbered/quotient_metric_spectral_geometry/README.md) | [Dedicated 41-interface source snapshot](companions/qmsg1/README.md); no Zenodo DOI |
| QMSG-2: finite Heisenberg geodesic multiplicities | [Manuscript and PDF](../../papers/unnumbered/finite_heisenberg_geodesic_multiplicities/README.md) | [Companion source view](companions/qmsg2/README.md), software [DOI 24768146](https://doi.org/10.5281/zenodo.24768146) |
| QMSG-3: symmetry-reduced moment reconstruction | [Manuscript and PDF](../../papers/unnumbered/symmetry_reduced_moment_reconstruction/README.md) | [Companion source view](companions/qmsg3/README.md), software [DOI 24770024](https://doi.org/10.5281/zenodo.24770024) |

## Identities and boundaries

The QMSG-2 and QMSG-3 directories are separate GitHub source views of the
deposited proof packages. Their original manifests and Lean source bytes
are retained. Full standalone ZIP files are available from Zenodo, not
duplicated in Git. QMSG-3 reuses the manuscript and bibliography in
`papers/unnumbered`; its standalone replay script and archive-only context
remain in the Zenodo ZIP. Repository navigation is not part of the archived
proof input inventory. The current DOI links and source projections are in
[the downstream archive index](../../docs/release-anchors/qmsg-lean-companions-v1.json).
The two companion DOIs do not assign paper DOIs to the reader drafts.

QMSG-1's finite Lean interfaces do not formalize its external Dirichlet-GRH
estimate or asymptotic passage. QMSG-3's rational Proposition A.2 and its
degree-three consequence are not in either Lean audit. Each companion's
own map controls its scope; sharing a module name across snapshots does
not make their bytes or proof ownership interchangeable.

## Finite controls

`controls/` contains the selected Python implementations and tests.
`controls/results/` preserves five bounded historical reports and their
source-hash fields without promoting them to all-parameter proofs.
These files keep their original source bytes, including historical status
fields. Floating spectral calculations are numerical observations; exact
BFS and integer counts have their stated finite domains.

The only non-standard Python requirement for these controls is NumPy;
`controls/requirements.txt` pins the tested 2.1.3 version.
From the repository root:

```sh
python -m pip install -r experiments/quotient_metric_spectral_geometry/controls/requirements.txt
python -O -B experiments/quotient_metric_spectral_geometry/validate_public_sources.py
python -B -m unittest discover -s experiments/quotient_metric_spectral_geometry/controls -p 'test_*.py'
python -B -m unittest discover -s experiments/quotient_metric_spectral_geometry/controls/sl2_tower -p 'test_*.py'
```

`public-sources.v1.json` binds only this package's publication inputs, not
mutable shared files such as the repository root `.gitattributes` or TeX
builder. The local attribute files preserve archived bytes on checkout.
The source validation checks the pinned archive manifests, retained Lean
bytes, and shared manuscript context. It does not download or revalidate
the full Zenodo ZIPs, and is not a Lean proof replay.

## Lean replay

All three snapshots use Lean 4.33.0 and the same pinned Mathlib revision,
but have independent local source closures. Acquire dependencies and the
Mathlib cache in the selected `lean/` directory with `lake exe cache get`.

For QMSG-1, return to the repository root and run:

```sh
python -O -B experiments/quotient_metric_spectral_geometry/validate_public_sources.py --lean-qmsg1
```

For QMSG-2, its original replay script still works in the retained source
view. For the deduplicated QMSG-3 view, use:

```sh
python -O -B experiments/quotient_metric_spectral_geometry/validate_public_sources.py --lean-qmsg3
```

To run QMSG-3's original standalone replay and its verifier tests, download
and extract the Zenodo ZIP. No `.lake` cache or project compilation
artifact is committed. The lightweight GitHub workflow checks
publication bytes and finite controls; it does not claim a remote Lean
rebuild or a Python-to-Lean refinement proof.

Research plans, related-work audits, old PDF variants, personal review
notes, correspondence and temporary build outputs remain outside this
public source selection. Code is MIT; paper sources are CC BY 4.0, subject
to the licenses carried by each archived snapshot.
