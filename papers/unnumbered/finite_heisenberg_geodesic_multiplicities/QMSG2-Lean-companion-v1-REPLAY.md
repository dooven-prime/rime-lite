# QMSG-2 Lean companion replay

Date: 3 December 2026. The archive `QMSG2-Lean-companion-v1.zip` is a
byte-identical copy of the existing frozen QMSG-2 source package.

- ZIP SHA-256: `C2DCF3507E4C3FA0DF5882E2DB8DBA3E3BDB5DC4117E2A6378BB3AC4B20CAD22`
- Embedded manifest SHA-256: `b72eea6bf77c5ee7d13083bddd6ffc19b8e46cd843cc3907ff45a96e5a0b9bec`
- Lean: `leanprover/lean4:v4.33.0`
- Mathlib revision: `db584cd6d46c92f209a44c0f1c829460d327499d`

The ZIP was extracted into a fresh directory. Its member set and all 36
manifest-bound input hashes matched. From the extracted root, the following
checks passed:

```text
python -B replay_qmsg2.py --verify-inputs-only
QMSG-2 input hashes match (36 files).

python -B replay_qmsg2.py --lake <Lean-4.33.0-lake-executable>
QMSG-2 kernel replay passed (36 files, 18 audited declarations).
Manifest SHA-256: b72eea6bf77c5ee7d13083bddd6ffc19b8e46cd843cc3907ff45a96e5a0b9bec
```

The replay used local compiled dependency caches for speed, but built the
extracted QMSG-2 sources and checked the dependency revisions, source hashes,
and axiom sets. The frozen inputs include the shared QMSG module tree; the
18-declaration audit concerns the QMSG-2 statements selected by `QMSG2Audit`.
No source or manifest byte was modified. This is a kernel replay of those
stated Lean declarations, not an independent review of the manuscript's
mathematical interpretation or literature positioning.
