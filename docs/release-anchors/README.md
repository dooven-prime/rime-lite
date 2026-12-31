# Post-Release Anchors

These records are downstream publication metadata. They bind immutable Git
content identities (tags or explicit commits) and pre-release evidence roots to files actually deposited at
Zenodo. They are not members of the paper-owned pre-release closures and do
not rewrite manifests or receipts that accurately recorded a candidate state.

| Paper release | Anchor |
|---|---|
| Paper I v3.0 and separate Lean companion | [paper1-v3.0-publication.json](paper1-v3.0-publication.json) |
| Paper II v3.0 and separate Lean companion | [paper2-v3.0-publication.json](paper2-v3.0-publication.json) |
| Paper III v3.0 and separate Lean companion | [paper3-v3.0-publication.json](paper3-v3.0-publication.json) |
| Paper IV v3.0, PDF only | [paper4-v3.0.json](paper4-v3.0.json) |
| Paper V v3.0, PDF only | [paper5-v3.0.json](paper5-v3.0.json) |
| Paper VII v3.0 and separate Lean companion | [paper7-v3.0-publication.json](paper7-v3.0-publication.json) |
| Paper XVI v1.0 | [paper16-v1.0.json](paper16-v1.0.json) |
| Paper XVII v1.0 | [paper17-v1.0.json](paper17-v1.0.json) |
| Paper XVIII v1.0 | [paper18-v1.0.json](paper18-v1.0.json) |
| Paper XIX v1.0, PDF only | [paper19-v1.0.json](paper19-v1.0.json) |
| Paper XX v2.0, PDF only | [paper20-v2.0.json](paper20-v2.0.json) |
| Paper XXI v2.0, PDF only | [paper21-v2.0.json](paper21-v2.0.json) |
| Paper XXII v2.0, PDF only | [paper22-v2.0.json](paper22-v2.0.json) |
| Paper XXIII v1.0 | [paper23-v1.0.json](paper23-v1.0.json) |
| Paper XXVI v2.0, PDF only | [paper26-v2.0.json](paper26-v2.0.json) |
| Paper XXVII v2.0, reader and mathematical supplement | [paper27-v2.0.json](paper27-v2.0.json) |
| Paper XXVII v1.0 | [paper27-v1.0.json](paper27-v1.0.json) |
| Paper XXVIII v1.0 | [paper28-v1.0.json](paper28-v1.0.json) |
| Paper XXIX v1.0 | [paper29-v1.0.json](paper29-v1.0.json) |
| Paper XXX v1.0 | [paper30-v1.0.json](paper30-v1.0.json) |
| Paper XXXI v1.0 | [paper31-v1.0.json](paper31-v1.0.json) |
| Paper XXXII v1.0 | [paper32-v1.0.json](paper32-v1.0.json) |
| Paper XXXIII v1.0 | [paper33-v1.0.json](paper33-v1.0.json) |
| Paper XXXIV v1.0 | [paper34-v1.0.json](paper34-v1.0.json) |
| Paper XXXV v1.0 | [paper35-v1.0.json](paper35-v1.0.json) |
| Paper XXXVI v1.0 | [paper36-v1.0.json](paper36-v1.0.json) |
| Paper XXXVII v1.0 | [paper37-v1.0.json](paper37-v1.0.json) |
| Paper XXXVIII v1.0 | [paper38-v1.0.json](paper38-v1.0.json) |
| Paper XXXIX v1.0 | [paper39-v1.0.json](paper39-v1.0.json) |
| Paper XL v1.0 | [paper40-v1.0.json](paper40-v1.0.json) |
| Paper XLI v1.0 | [paper41-v1.0.json](paper41-v1.0.json) |
| Paper XLII v1.0 | [paper42-v1.0.json](paper42-v1.0.json) |
| Paper XLIII v1.0 | [paper43-v1.0.json](paper43-v1.0.json) |
| Paper XLIV v1.0 | [paper44-v1.0.json](paper44-v1.0.json) |
| Paper XLV v1.0 | [paper45-v1.0.json](paper45-v1.0.json) |
| Paper XLV v2.0 and separate Lean companion | [paper45-v2.0-publication.json](paper45-v2.0-publication.json) |
| Fusion-log representation v0.1 (unnumbered, PDF only) | [fusion-log-representation-v0.1.json](fusion-log-representation-v0.1.json) |
| Paper XLVI v1.0 | [paper46-v1.0.json](paper46-v1.0.json) |
| Paper XLVII v1.0 | [paper47-v1.0.json](paper47-v1.0.json) |
| Paper XLVII v1.1 | [paper47-v1.1.json](paper47-v1.1.json) |
| Paper XLVIII v1.0 | [paper48-v1.0.json](paper48-v1.0.json) |
| Paper XLIX v1.0 and separate Lean companion | [paper49-v1.0-publication.json](paper49-v1.0-publication.json) |
| Paper L v1.0 and separate Lean companion | [paper50-v1.0-publication.json](paper50-v1.0-publication.json) |
| Paper XLVII Lean companion v1.1 | [paper47-lean-companion-v1.1.json](paper47-lean-companion-v1.1.json) |
| Farey bad-prime depth v0.1 (unnumbered, PDF only) | [farey-bad-prime-depth-v0.1.json](farey-bad-prime-depth-v0.1.json) |
| Endogenous incidence profiles v0.1 (unnumbered, PDF only) | [endogenous-incidence-profiles-v0.1.json](endogenous-incidence-profiles-v0.1.json) |

Paper I v3.0's paired anchor binds the reader PDF, 37-member Lean source
ZIP and checksum sidecar to the annotated content tag `paper1-v3.0` at
`e12eabe6f1bd44ce534cd6d93b5cf4ba156a5c13`. Both records publish reciprocal
supplement relations. The ZIP has 17 Lean files and 36 manifest-bound inputs;
hosted runner receipts remain separate GitHub Actions evidence. Frozen
import and candidate status text remains unchanged. Use the downstream
[publication verifier](../../tools/release/paper1_v3/publication.py) and
[archive navigation](../../tools/release/paper1_v3/README.md); later consumers
retain their own versioned proof ownership and inputs.

Paper II v3.0's paired anchor binds the reader PDF, 37-member Lean source
ZIP and checksum sidecar to the annotated content tag `paper2-v3.0` at
`c09b83d97ac8f21b0ab7e681f99cad98e2fcfede`. Both records publish reciprocal
supplement relations. The ZIP has 24 Lean files and 36 manifest-bound inputs.
The earlier [PDF-only anchor](paper2-v3.0.json) still binds the original
paper deposit. Hosted runner receipts remain separate GitHub Actions
evidence. Frozen candidate status text remains unchanged. Use the downstream
[publication verifier](../../tools/release/paper2_v3/publication.py) and
[archive navigation](../../tools/release/paper2_v3/README.md); later consumers
retain their own versioned proof ownership and inputs.

Paper III v3.0's paired anchor binds the reader PDF, 39-member Lean source
ZIP and checksum sidecar to the annotated content tag `paper3-v3.0` at
`15529e0cd8e848d13dde339bd7bfd032eba37e4d`. Both records publish reciprocal
supplement relations. The ZIP has 29 Lean files and 38 manifest-bound inputs.
The earlier [PDF-only anchor](paper3-v3.0.json) still binds the original
paper deposit and retained composition observation. Hosted runner receipts
and numerical controls remain outside the Lean archive. Frozen candidate
status text remains historical. Use the downstream
[publication verifier](../../tools/release/paper3_v3/publication.py) and
[archive navigation](../../tools/release/paper3_v3/README.md).

Paper IV v3.0's anchor binds the single reader PDF to `paper4-v3.0`, along
with the candidate manifest, local reader receipt, and retained registration
observation. Lean sources remain in GitHub; no software deposit or Lean ZIP
is represented by the paper DOI. The separate hosted acceptance receipt is a
downstream supplement, not a PDF member or part of the frozen candidate.
Use the [publication navigation](../../tools/release/paper4_v3/README.md).

Paper V v3.0's anchor binds its single 14-page reader PDF to `paper5-v3.0`
and the accepted candidate and reader evidence. Lean sources and exact
computational controls remain at the fixed Git tag; the DOI does not
represent a software deposit. The separate hosted acceptance records 52
bound files, the characteristic-zero replay, seven finite controls, and
227 axiom audits with zero Lean warnings. Frozen candidate status remains
historical. Use the [publication navigation](../../tools/release/paper5_v3/README.md).

Paper XIX v1.0's anchor binds the single reader PDF to `paper19-v1.0`, along
with the candidate manifest and local reader receipt. Lean sources and the
exact rational control remain in GitHub; no software deposit or Lean ZIP is
represented by the paper DOI. The separate hosted acceptance receipt is a
downstream supplement, not a PDF member or part of the frozen candidate.
Use the [publication navigation](../../tools/release/paper19_v1/README.md).

Paper XX v2.0's anchor binds its single reader PDF to `paper20-v2.0` and
the accepted candidate and reader evidence. Lean sources and computational
controls remain in GitHub; the DOI does not represent a software deposit.
The separate hosted acceptance records 86 bound files, the strict
five-library build, and 51 axiom audits with zero warnings. Use the
[publication navigation](../../tools/release/paper20_v2/README.md).

Paper XXI v2.0's anchor binds the single reader PDF to `paper21-v2.0`.
The frozen Lean sources and exact counting replay remain in GitHub, separate
from the PDF-only Zenodo record.

Paper XXII v2.0's anchor binds the reader PDF to `paper22-v2.0`. The
finite controls and Lean proofs remain at that tag, including the
arithmetic companion added after the v1 paper release.

Paper XXVI v2.0's anchor binds the single deposited reader PDF to
`paper26-v2.0`. The finite replays and Lean companion remain at that tag.

Paper XXVII v2.0's anchor binds the reader and the Five-Cell Elimination
Supplement to `paper27-v2.0`. The Lean sources, bridge contract, and finite
replays are fixed at that tag, outside the Zenodo deposit.

Paper XLI's anchor binds its tagged candidate manifest and local replay
receipt to the single reader PDF deposited at Zenodo. The historical HAL
submission and inherited Lean companion remain separately identified; the
DOI does not assert that those files were deposited.
The downstream [BFS-lock audit](../../tools/release/verify_paper41_bfs_lock.py)
checks the inherited replay script and saved result against the immutable
tagged lock before running the finite replay. This supplements, but does not
change, the tagged candidate validator or its local receipt.
The XLI candidate CI checks that current owner files match `paper41-v1.0`,
then replays the validator from that tag. Later shared `.gitattributes`
changes are not substituted into the frozen candidate manifest.
Paper XLII's anchor follows the same downstream boundary for its proper-arc
reader PDF; its historical submission and separately archived Lean source
remain independently versioned.
Paper XLIII's anchor follows the same downstream boundary for its future-event
reader PDF. Its historical HAL submission and separately archived Lean source
remain independently versioned.
The XLII and XLIII candidate CI workflows likewise reject in-place owner
changes and replay their immutable content tags; later shared build and
line-ending policy changes are outside those frozen candidate inputs.
Paper XLIV's anchor binds its first numbered reader PDF to the immutable
content tag. The tagged candidate manifest and critical-window review remain
pre-release evidence; the PDF-only DOI does not separately archive the Lean
milestone or bounded controls. Pre-release status text in the tagged README
records the state at content freeze, while this anchor records publication.
The [state-search source lock](supplements/paper44-state-search-source.v1.json)
is a post-release supplement checked by
[`verify_paper44_state_search.py`](../../tools/release/verify_paper44_state_search.py).
It binds a control dependency present in `paper44-v1.0` but omitted from the
candidate manifest; it does not rewrite or retroactively complete that manifest.
Paper XLV v1.0's anchor binds its first numbered reader PDF and tagged candidate
manifest to the Zenodo record. The PDF-only DOI does not separately archive
the Lean sources or finite controls; their source evidence remains at the
immutable content tag. Pre-release status in tagged files is historical.
Paper XLV v2.0's paired publication record binds the separate reader PDF,
181-member software ZIP and checksum sidecar to accepted content commit
`87861777a9fab135b2b9a8a8e2f5cceed2aa899d`. Both deposited records are public
and publish reciprocal supplement relations. The software v2.0 continues the
M5 version series and cites M4-B as a source; neither historical record is
rewritten. The release tag has not been created, so the record uses the
explicit accepted commit and makes no tag-binding claim. Frozen candidate
manifests, proof inputs, receipts and archive bytes remain unchanged.

Paper XLVI's anchor binds its numbered reader PDF and tagged development
manifest to the Zenodo record. The manifest's candidate status remains the
state at content freeze; publication does not turn it into a Lean release
certificate. The PDF-only DOI does not separately archive the Lean sources
or bounded controls.
Paper XLVII v1.0's anchor binds its tagged candidate manifest and local Lean replay
receipt to the exact reader PDF deposited at Zenodo. Their pre-release status
remains historical; the PDF-only DOI does not separately archive the Lean
sources or local receipt.
Paper XLVII v1.1 has two separate deposits. The paper anchor binds the reader
PDF to `paper47-v1.1`; the companion anchor binds the complete reproduction
ZIP and all 234 members to the same immutable content tag. The latter includes
205 Lean source files and the local replay receipt. The separately retained
GitHub-hosted receipt checks the same source manifest but is not represented
as an archived ZIP member. Reciprocal supplement relations connect the two
Zenodo records. Status text in the frozen candidate remains unchanged; these
downstream anchors record publication without rewriting that evidence.

Paper XLVIII's anchor binds its six-page reader PDF to `paper48-v1.0` and
the tagged candidate, build, Lean-replay and finite-control records. Only the
PDF is deposited under the paper DOI; proof sources remain at the content
tag and CI receipts remain separate GitHub Actions artifacts. Candidate-state text at the
content tag records the pre-publication state and remains unchanged.

Paper XLIX uses a paired paper/code anchor at the explicit accepted commit
`d95f414e2a8b2996481e3a1c1ed1f17b324ad938`, also fixed by the annotated
content tag `paper49-v1.0`. Reciprocal supplement relations connect the records.
The paper DOI deposits only the reader PDF. The companion DOI deposits the
132-member PDF-free ZIP and its checksum sidecar, including 107 Lean files
and the original accepted CI evidence. The archive support and frozen proof
inputs remain distinct. Use
[`verify_paper49_publication.py`](../../tools/release/verify_paper49_publication.py)
for this paired record, including the tag object and its source commit;
the older tag-based schema and
validation contracts are unchanged.

Paper L's paired anchor binds its nine-page reader PDF and the separate
189-member Lean ZIP and checksum sidecar to `paper50-v1.0` at accepted
commit `b8c7f587c95ddfde3acef6bb83db872fdb6dc89d`. The ZIP contains all 157
local and vendored Lean source files but excludes `papers/` and reader-only
build materials. The hosted CI receipt remains separate evidence, not an
archived ZIP member. Both Zenodo records publish reciprocal supplement
relations. Frozen candidate and extraction-state text remains historical;
the DOI backfill does not alter proof ownership, source bytes or receipts.

The Paper XL anchor binds a [post-release fixed-controls audit](../../tools/release/verify_paper40_fixed_controls.py)
as a supplement outside its immutable tag. The audit checks the nine retained
fixed cases, the 84-to-72 comparison, and the seven-position continuation
against explicit expectations. It does not change the tagged validator or
upgrade the original local receipt to independent validation.

Paper XXVII's tagged README names a `claim-surface-map.json` that was absent
from the release tag. The historical package remains unchanged. Its anchor
records that defect and binds a separately located
[post-release supplement](supplements/paper27-claim-surface-map.v1.json); the
supplement is not represented as original release content.

Paper XVII's manuscript evidence table resolves historical bytes at commit
`99e2ac5a57afed27e5f213f658ddd5c3e6e93932`. That commit is published on
`codex/paper17-draft`, but is not an ancestor of `paper17-v1.0`. A checkout
fetched only from the release tag must first obtain the historical Git object:

```sh
git fetch origin refs/heads/codex/paper17-draft:refs/remotes/origin/codex/paper17-draft
git cat-file -e '99e2ac5a57afed27e5f213f658ddd5c3e6e93932^{commit}'
python experiments/paper17/validation/validate_manuscript_evidence_table.py
```

The validator still checks the exact commit and bound file digests. It does
not substitute the fetched branch tip or current HEAD. An offline checkout
containing only `paper17-v1.0` cannot run this historical check; this
post-release note does not make the tagged closure self-contained.

A paper may place reader figures and their renderers in its tagged release
identity when its manifest names their exact paths and digests. The Git tag
then anchors those bytes. A Zenodo DOI anchors only files actually deposited
in that record; depositing a reader PDF does not separately anchor an
undeployed PNG, source renderer, or broader figure directory.

Create and validate later records with
[`tools/release/post_release_anchor.py`](../../tools/release/post_release_anchor.py).
The fixed procedure and owner/consumer re-pin rule are documented in
[`POST_RELEASE_ANCHOR.md`](../../tools/release/POST_RELEASE_ANCHOR.md).

Publication anchoring proves byte identity only. It does not establish
theorem truth, scientific adequacy, validator independence, or authority for a
consumer to follow a later owner implementation without publishing a new
version and explicit re-pin.
