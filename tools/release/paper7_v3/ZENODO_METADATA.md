# Zenodo Metadata: Paper VII v3.0 Lean Companion

Published software record:
[10.5281/zenodo.25709529](https://doi.org/10.5281/zenodo.25709529).
The fields below retain the software-deposit metadata. Frozen ZIP inputs
remain unchanged after DOI assignment; current identities are recorded in
the separate publication anchor.

## Main Fields

- Resource type: Software
- Title: Lean Companion to Incidence Geometry of Projected Operator Composition (RIME Paper VII v3.0)
- Creator: Chen, WuJun
- ORCID: 0009-0007-9561-2892
- Affiliation: Independent Researcher
- Version: 3.0
- Access: Open
- License: MIT License
- Language: English
- Publication date: the actual date of the software deposit

## Description

Lean 4 companion to WuJun Chen, *Incidence Geometry of Projected Operator
Composition* (RIME Paper VII, version 3.0), published separately at
https://doi.org/10.5281/zenodo.25708565.

The archive contains 34 Lean source modules: six Paper VII modules and
28 unchanged published inputs from Papers I--III. It includes the Lean
4.33.0 toolchain specification, a fully locked Mathlib dependency closure,
a 53-declaration axiom audit, statement-to-source correspondence, source
provenance, and a standalone input verifier and replay script.

The formalized results include the image--kernel criterion, rank-protection
identities, dimension and codimension arithmetic, carrier decomposition,
frame covariance and refinement identities, and the exact fixed-frame
Rubik route classification. They also include the 63-family and 19-orbit
census and the weighted finite-sum identity for natural-number weights.
Geometric dimension statements for algebraic varieties, singular-value
quantitative bounds, and the nonnegative-real-weight extension remain
paper proofs; this archive does not claim to formalize them.

The Lean proof sources and configurations are pinned byte-for-byte to public
Git commit be455ee1453593c63ce8b08cffeaacbb6edb3f1f. Archive support
documents and the replay script are separately hash-bound, not attributed
to that commit. The ZIP contains 44 files, of which 43 are individually
bound by the source manifest. It excludes the paper
PDF, numerical controls, internal coordination notes, compiled caches,
and runtime receipts. The paper DOI identifies the separate PDF, not this
software archive.

An independent-extraction replay rebuilt all 34 local modules and five
libraries and passed the 53-declaration axiom audit with zero warnings.
The package-owned build cache was absent at the start; matching external
dependency caches were reused. The source ZIP was unchanged by this replay.

The included verifier checks the complete source inventory without an
original repository checkout. The replay script builds all local modules
and five libraries with warnings treated as errors and checks exactly
53 declarations, accepting only propext, Classical.choice, and Quot.sound.
External dependency caches may be reused; a replay is not a network-cold
Mathlib rebuild or an independent review of the paper's mathematical
interpretation. Fresh receipts are separate from the source ZIP.

## Keywords

Lean 4; formal verification; projected operator products; image-kernel
incidence; rank protection; carrier decomposition; Rubik representation;
exact finite census; reproducible mathematics

## Related Identifiers

- Is supplement to: `10.5281/zenodo.25708565` (DOI; Preprint)
- Is derived from: `https://github.com/dooven-prime/rime-lite/tree/be455ee1453593c63ce8b08cffeaacbb6edb3f1f/experiments/paper7/lean` (URL; Software)

After this software DOI is public, the paper record may link back using
"Is supplemented by". Do not assign the PDF DOI to the software record.

## Upload Files

- `Paper_VII_v3.0_Lean_Companion.zip`
- `Paper_VII_v3.0_Lean_Companion.zip.sha256`

Do not upload the PDF, build caches, runtime logs, or local extraction paths
to this software record. The extraction/replay reports remain separate
verification evidence, not members of the source ZIP.

## File Verification

- ZIP size: 128,832 bytes
- ZIP SHA-256: `464b6440631d4d16a18a229d35c61b53d70ce1f5a4a480a53b7932bace86f418`
- Archive members: 44
- Manifest-bound inputs: 43
- Lean modules: 34
- Axiom-audit declarations: 53
- Lean warnings: 0
- Independent extraction replay: passed, reusing only external dependency caches
