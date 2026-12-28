# Paper III v3.0 Lean Companion: Publication Metadata

Published software: [10.5281/zenodo.25703249](https://doi.org/10.5281/zenodo.25703249).
Concept DOI: `10.5281/zenodo.25703248`. Publication date: 28 December 2026.
This is a separate software record, not a replacement paper deposit or a
new version of Paper II's companion. The following fields retain the upload
description. The frozen ZIP and its packaging-time README remain unchanged.

| Field | Value |
| --- | --- |
| Resource type | Software |
| Title | Lean Companion to Support-Graph Reachability and Matrix-Composition Obstructions (RIME Paper III, v3.0) |
| Version | 3.0 |
| Creator | Chen, WuJun |
| ORCID | 0009-0007-9561-2892 |
| Affiliation | Independent Researcher, or leave the affiliation field empty |
| License | MIT |
| Access | Open |
| Language | English |

## Description

This source-frozen Lean 4 companion supports RIME Paper III, version 3.0,
*Support-Graph Reachability and Matrix-Composition Obstructions:
Image--Kernel Mismatch with a Rubik-Cube Case Study*. The paper is archived
separately at https://doi.org/10.5281/zenodo.25516456.

The archive contains 29 Lean source files: six Paper III files, 16
byte-identical Paper I v3.0 dependencies, and seven byte-identical Paper II
v3.0 dependencies. The sources are taken from the accepted annotated tag
paper3-v3.0, commit 15529e0cd8e848d13dde339bd7bfd032eba37e4d. Included
toolchain and Lake locks fix Lean 4.33.0 and Mathlib revision
db584cd6d46c92f209a44c0f1c829460d327499d.

The formalization covers the image--kernel and promotion criteria,
all-length physical-block obstructions, the exact Rubik direct support
graph, and the disjoint-support distance census. The package includes a
theorem-to-source map, source provenance, a SHA-256 file manifest and a
standalone replay script. The script checks source identities, builds
the four libraries with warnings as errors, and checks the 63 declared
axiom reports against propext, Classical.choice and Quot.sound.
Reproduction requires Python 3.12 or later and the declared Lean toolchain.

An independent extraction replay rebuilt all 29 Lean files without an
existing project build cache and passed the strict four-library build and
all 63 axiom audits with zero warnings. Matching locked external dependency
caches were reused.

The paper PDF, numerical controls, compiled project outputs and external
dependency caches are excluded. External dependencies must be obtained
separately. Reuse of matching dependency caches is permitted and is not a
claim of a network-cold Mathlib rebuild.

## Keywords

Lean 4; formal verification; image--kernel criterion; matrix composition;
support graph; Rubik cube; invariant subspaces; spectral projectors.

## Related Identifiers

| Relation from this software record | Identifier | Type |
| --- | --- | --- |
| Is supplement to | 10.5281/zenodo.25516456 | DOI |
| Is derived from | https://github.com/dooven-prime/rime-lite/tree/paper3-v3.0 | URL |
| References | 10.5281/zenodo.25369364 | DOI |
| References | 10.5281/zenodo.25548781 | DOI |

The reciprocal software supplement link in the paper metadata and the
software-to-paper link have both been verified. The downstream paired
anchor binds both published records to the accepted source and actual
downloaded bytes; no source-frozen ZIP byte was changed to insert the DOI.

## Files

- `Paper_III_v3.0_Lean_Companion.zip`
- `Paper_III_v3.0_Lean_Companion.zip.sha256`

Use the local extraction receipt to check the ZIP hash and replay result
before upload. Runtime logs and receipts need not be deposited as software
inputs; they remain separate verification evidence.
