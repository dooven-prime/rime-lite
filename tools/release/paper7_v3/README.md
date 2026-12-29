# Paper VII v3.0 Published Archives

- Paper PDF: [10.5281/zenodo.25708565](https://doi.org/10.5281/zenodo.25708565)
- Lean-only source ZIP: [10.5281/zenodo.25709529](https://doi.org/10.5281/zenodo.25709529)
- [Publication byte binding](../../../docs/release-anchors/paper7-v3.0-publication.json)
- Content tag: `paper7-v3.0`, resolving to `be455ee1453593c63ce8b08cffeaacbb6edb3f1f`

Both public deposits and their reciprocal supplement relations have been
checked. The ZIP and checksum sidecar were downloaded and matched to their
local SHA-256 values; the paper PDF also matched byte-for-byte. The ZIP
contains 44 members and 43 manifest-bound inputs, with 34 Lean modules.
Its independent-extraction five-library build and 53-target audit passed
with zero warnings, reusing only external dependency caches.

The tagged READMEs and source manifests describe their state before the
software DOI and content tag were assigned. That historical wording is
not a current archive status. This navigation and the publication anchor
are downstream metadata, not members of the frozen content tag or ZIP.

## Verify Publication Identity

```sh
python -O -B tools/release/paper7_v3/publication.py --download-deposits --check-remote
```

This verifies the annotated tag, public deposit bytes, embedded source
manifest, all proof-source identities, and the reciprocal supplement
relations. It does not rebuild Lean or substitute byte checks for the
recorded proof replay. Downloads remain under `output/`.

## Reconstruct the Source Package

This builder creates a separate Lean-only companion to the published
[Paper VII v3.0 PDF](https://doi.org/10.5281/zenodo.25708565).
Proof sources and configurations are read from public Git commit
`be455ee1453593c63ce8b08cffeaacbb6edb3f1f`, not from the working checkout.
The license is also read as exact Git blob bytes, independent of line-ending
settings. Archive support files have their own manifest hashes.

```sh
python -O -B tools/release/paper7_v3/package_companion.py
```

The default ZIP is `output/releases/Paper_VII_v3.0_Lean_Companion.zip`.
A checksum sidecar and extraction report are written next to it. The ZIP
contains 44 files, including 34 Lean modules and a 43-input source manifest.
It excludes papers, PDFs, numerical controls, internal coordination notes,
compiled caches and runtime evidence.

To additionally rebuild the freshly extracted sources:

```sh
python -O -B tools/release/paper7_v3/package_companion.py --lake lake
```

`--dependency-cache <packages-directory>` may reuse matching external
dependency checkouts and their compiled caches. No package-owned build
cache is reused. The extraction's strict five-library build, 53-target
audit, receipts and logs remain separate from the immutable source ZIP.
Without `--lake`, only extraction and input verification are claimed.

The upload metadata is in [ZENODO_METADATA.md](ZENODO_METADATA.md).
Only the ZIP and its `.sha256` sidecar belong in the software deposit.
