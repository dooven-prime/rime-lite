# Paper IV: Version 3.0 Companion Preparation

The [canonical manuscript](../../papers/paper4/Paper%20IV.md),
[v3 reading copy](../../papers/paper4/paper4_v3_arxiv.pdf) and
[paper-owned bibliography](../../papers/paper4/references-v3.bib) use the
current mathematical statement numbering. This remains a review candidate,
not a frozen release or publication assignment.

## Candidate and Publication

The [candidate manifest](candidate-manifest.v3.json) binds the reader PDF,
manuscript, bibliography, proof sources, numerical controls, retained local
evidence, and candidate workflow. Shared reader-build inputs are bound to
their historical Git objects, not to later mutable files on `master`.

```sh
python -O -B experiments/paper4/validation/release_v3.py verify
```

Zenodo publication for this version is **PDF only**. Lean sources and
numerical controls remain in the repository package. Candidate verification
checks retained bytes and does not by itself constitute Lean acceptance.
Fresh runner evidence is required for the candidate CI gate.

The [v1](../../papers/paper4/paper4_v1_arxiv.pdf),
[v2](../../papers/paper4/paper4_v2_arxiv.pdf) and
[v2.1](../../papers/paper4/paper4_v2.1_arxiv.pdf) readers retain their
historical bytes. The former unversioned filename is relocated to the v2.1
name; it is not reused for the v3 reader.

## Reading Copy

```sh
python -B experiments/paper4/validation/build_v3_reader.py
```

The build uses the shared numbered-paper pipeline in `papers/tex/`, with
the paper-local [reader profile](reader-profile.v3.json): 11-point body type,
22 mm margins, numbered `plainurl` references and local figure/page-break
settings. It checks all 18 named statements, 14 proof blocks, statement
numbers, three figures, reference resolution, glyphs and box overflow before
writing `paper4_v3_arxiv.pdf`. Generated TeX and logs stay under
`output/paper4-v3/reader/`; `reader-build.run.json` records the exact inputs
and output digest separately from the historical PDFs.

Editorial numbering changes do not rename Lean declarations. In particular,
the source identifier `cor_7_1_exact_rubik_collision_quotient` now maps to
Corollary 7.5; [FORMALIZATION_MAP.v3.md](FORMALIZATION_MAP.v3.md) records
the complete correspondence.

## Lean Source Intake

`lean/` contains 29 Lean files and three configuration files: four Paper IV
modules, its library root and audit file, 16 Paper I dependencies and seven
Paper II dependencies. The upstream copies match the fixed `paper1-v3.0`
and `paper2-v3.0` content commits. The supplied Lean 4.33.0 toolchain,
Mathlib revision and dependency lock are preserved. Adaptations to Paper IV
imports and configuration are recorded separately from the included source
hashes. [FORMALIZATION_MAP.v3.md](FORMALIZATION_MAP.v3.md) gives the
declaration correspondence; [RELEASE_NOTES.v3.md](RELEASE_NOTES.v3.md)
summarizes the mathematical changes.

The [source manifest](source-manifest.v3.json) records the imported bytes,
omitted members and unchanged legacy inputs.
It is the single source-hash inventory; the redundant vendor text inventory,
editorial diff, proposed global documentation patch and historical logs are
not copied into this package. Reader prose remains editable without rebinding
the proof sources.

```sh
python -O -B experiments/paper4/validation/validate_sources_v3.py
python -B -m unittest discover -s experiments/paper4/tests -v
python -B experiments/paper4/validation/replay_v3_lean.py --serial --lake lake
```

The validator checks the included sources and does not require a private
archive. These are static intake checks, not a Lean build or kernel audit. The supplied historical logs report a
locally modified Mathlib checkout; fresh acceptance must use clean dependency
sources at the locked revisions. The intake manifest retains its initial
`NOT_RUN` fields; subsequent proof replays have separate runtime receipts.
Reader-build evidence is separate from both source intake and Lean replay.

### Dependency Boundary

The dependency direction is `RubikSpectralCert` (Paper I v3) ->
`Paper2.Interface` (Paper II v3) -> `Paper4.Interp` and the Paper IV census
and spectrum modules. The original `Paper4.Hermitian` and `Paper4.Joint`
copies are omitted rather than maintained as duplicate proofs. Their
registration declarations are audited under the published `Paper2` namespace.
All upstream sources are local fixed-byte copies, not path dependencies on
a mutable sibling checkout.

Proposition 8.2 combines the exact collision census with the published Paper II
direct graph. Its missing S5--S7 edge means exact zero for every one of the
18 generators. Both endpoint sectors have EO support, so the proposition
does not decide the two-step products through S6. No Paper III Lean sources
are required for this upgrade; its manuscript citation remains separate from
the Lean dependency graph.

From `experiments/paper4/lean/`, the supplied build commands are:

```sh
lake build
lake env lean Paper4AxiomAudit.lean
```

The default targets are `Paper4` and `Paper4AxiomAudit`. The direct audit
command reruns all 34 requests even when build outputs are cached. Matching
dependency caches may be reused, but a fresh package replay remains separate
from historical build logs.

The strict local replay checks all nine external Git revisions and clean
source checkouts, builds all four library targets with warnings as errors,
and executes the 34-request audit:

```sh
python -O -B experiments/paper4/validation/replay_v3_lean.py --serial --lake lake
```

It writes logs and `lean-replay.run.json` under `output/paper4-v3/`,
separate from retained inputs. Serial mode builds local modules in import
order; the audit uses one elaboration thread. A successful receipt concerns
this dependency adaptation, not reader, CI or release acceptance. Matching
external caches may be reused; this is not a network-cold Mathlib rebuild.
CI and publication identity remain separate from this local reading copy.

## Legacy Computational Support

The controls and saved results below retain their original bytes and scope.
They are not new v3 acceptance evidence. Exact rational census checks,
numerical operator registration and the supplied exact Lean statements have
distinct roles.

## Exact theorem controls

The rectangular family $P_{\mathrm{rect}}(a,b)$ and its sole interior collision at
$b/(a+b)$ are proved symbolically in Proposition 4.2. They do not consume a
Rubik computation or a numerical result artifact. The diagonal negative
control in Proposition 8.1 is likewise an exact theorem-level counterexample:
collision adjacency alone cannot imply transport adjacency or projected
composition.

## Exact explicit arrangement

```text
python experiments/paper4/validation/rubik_collision_quotient.py
```

This script uses exact `Fraction` arithmetic on the independently declared
weighted rational set `P_9`. It verifies the complete 36-pair certificate,
endpoint and interior quotient
classes, pair multiplicities, layer-count drops, all open-chamber branch
orders on `[0,1]`, and the exact weighted quotient at `alpha=2/3`. It does not
prove that `P_9` is the exact Rubik joint spectrum.

## Numerical Rubik registration

```text
python experiments/paper4/validation/rubik_joint_spectrum_registration.py
```

This script reconstructs the complex128 QT/HT operators and reports
Hermiticity, normality, commutation, `A_18` reconstruction, projector
identities, ranks, joint-eigen residuals, raw-to-`P_9` table discrepancies,
`L_infinity` joint-point separation, and coordinate-matched projector stability
across tolerances. The registration is deterministic: it diagonalizes QT,
diagonalizes HT inside each numerical QT cluster, and globally matches the raw
coordinates to `P_9`. It performs no rational reconstruction. A successful run
writes:

```text
results/rubik_joint_spectrum_registration_v2_1.observation.json
```

Check whether the cached observation matches all declared sources without
repeating the matrix construction:

```text
python experiments/paper4/validation/rubik_joint_spectrum_registration.py --check-result
```

The published v2.0 observation at
`results/rubik_joint_spectrum_registration.observation.json` is immutable.
The producer defaults to the distinct v2.1 candidate path above and never
refreshes the v2.0 bytes.

The registration and its JSON snapshot form the numerical Computational
Certificate 6.1, not an exact commutation or rational-spectrum proof.
The v3 draft instead supplies Lean statements for the R1--R3 obligations;
these do not change the status or bytes of the older numerical observation.

## Transport comparison

```text
python experiments/paper4/validation/v59_collision_vs_transport.py
```

This retained script compares the exact collision triangle with numerically
registered direct-support data. It remains a consistency control, not the
proof of the current Proposition 8.2: the exact chain follows from Paper II's
published ten-edge graph. The script and its numerical role are preserved
without rebinding historical evidence or deciding two-step compositions.

## Presentation

`results/figure_data.json` is a source-addressed display record for the exact
finite arrangement. `figures/paper4/render.py` reads that record and renders
the three manuscript figures without rerunning either numerical Rubik audit.

Only the `validation/` paths are active; historical releases retain their own
source snapshots.
