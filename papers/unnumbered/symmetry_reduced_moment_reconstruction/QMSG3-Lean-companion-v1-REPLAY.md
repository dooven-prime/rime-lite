# QMSG-3 Lean companion replay

Date: 3 December 2026. The source archive `QMSG3-Lean-companion-v1.zip`
was independently extracted and its QMSG modules rebuilt with Lean 4.33.0.

- ZIP SHA-256: `a37aa979807668467cb10a78f9700ddb0e4e1a67b31f43bba2c07e4eb731265a`
- Embedded manifest SHA-256: `f2a8fa2258fd7eb2e88ed57efe548ba15b24bde5d9b22c7bb45d2808ccb90b41`
- Structured replay receipt SHA-256: `f2fa379fd9616dc3f8523e5c747c1e11ef2cd3bbd89e2442f48ab83743fc3e81`
- Toolchain: `leanprover/lean4:v4.33.0`
- Mathlib: `db584cd6d46c92f209a44c0f1c829460d327499d`

## Acceptance

The archive contains exactly 44 members: 43 manifest-bound inputs and the
manifest itself. All input hashes match; no build cache is included.
Repackaging the frozen inputs produced the same ZIP SHA-256.

The following checks passed from the delivered archive's extraction:

```text
python -O -B -m unittest -v test_replay
Ran 9 tests: OK

python -O -B replay_qmsg3.py --lake <Lean-4.33.0-lake> --receipt <new-json-path>
QMSG-3 kernel replay passed (43 inputs, 78 audited declarations).
Manifest SHA-256: f2a8fa2258fd7eb2e88ed57efe548ba15b24bde5d9b22c7bb45d2808ccb90b41
```

The exact declaration inventories are 64 in `QMSG.QMSG3Audit` and 14 in
`QMSG.QMSG3MomentSupplementAudit`, with no overlap. Each reported axiom set
is a subset of `propext`, `Classical.choice`, and `Quot.sound`. The replay
also verified all dependency Git revisions and working trees against the
lock. It emitted the separate machine-readable
`QMSG3-Lean-companion-v1-REPLAY.json` only after success.

The extraction reused locally seeded, pinned dependency checkouts and their
compiled caches through an external cache directory. No QMSG project build
artifact was copied into the extraction. This was a fresh project-source
build and audit, not a compilation of all Mathlib dependencies from source.
The external cache path is not included in the ZIP or needed by its replay
instructions, which acquire the same dependencies through Lake.

## Scope

The archive includes the corresponding manuscript Markdown and bibliography
as theorem-identification context. Its `FORMALIZATION_MAP.md` distinguishes
the audited claims from paper-only arguments. In particular, Proposition
A.2's rational-point descent, the resulting degree-three Corollary 6.2,
Corollary 5.3's Cayley--Hamilton cutoff, and Theorem 7.1's paper-level
alphabet-conjugation argument are not promoted to Lean-proved results.
Finite Python examples are also outside this archive's acceptance.

This receipt records a local kernel replay, not external mathematical
review, literature validation, or a public archive identity. No DOI has yet
been assigned to this QMSG-3 companion.
