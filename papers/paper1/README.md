# Paper I: Version 3 Reading Copy

- [Version 3 local reading copy](paper1_v3_arxiv.pdf)
- [Canonical working manuscript](Paper%20I.md)
- [Version 3 bibliography](references-v3.bib)
- [Proof sources and source checks](../../experiments/paper1/README.md)
- [Version 3 statement map](../../experiments/paper1/FORMALIZATION_MAP.v3.md)

The v3 source replaces the former Markdown in place, following the numbered
paper layout. This reader pass condenses the abstract and repeated scope
statements, moves implementation details to the companion, and retains the
block calculations, trace criteria and matrix-coefficient proof. The exact
rotation convention is displayed explicitly. Scope and revision notes are
consolidated in the companion README rather than parallel review files.

| Version | PDF | Identity |
| --- | --- | --- |
| 1 | [Original reading copy](paper1_v1_arxiv.pdf) | [Zenodo record 21108197](https://zenodo.org/records/21108197), downloaded by the author |
| 2 | [Retained reading copy](paper1_v2_arxiv.pdf) | Byte-identical to the earlier canonical PDF in Git |
| 3 | [Current local reading copy](paper1_v3_arxiv.pdf) | Unpublished working version |

All reading copies have explicit version names; no unversioned PDF is used.
The 30-page v1 file matches the published record's `paper1_arxiv.pdf`
checksum, `md5:f495a2e40baca3848c05456682559d8d`. The v1 and v2 PDF bytes
are unchanged by the v3 build.
The existing public paper identity remains unchanged; no new DOI, content
tag, submission or publication is claimed here.

Build with:

```sh
python -B experiments/paper1/validation/build_v3_reader.py
```
