# Build and coverage checks

The Lean pin matches `F:\repos\AdventuresInMathematics\lean-toolchain`, read on
2026-12-10: `leanprover/lean4:v4.32.1`. No mathlib dependency has been added.
The default Lake build includes both Landau and Kaplansky.

```powershell
lake build
python scripts/test_kaplansky_coverage.py
python scripts/check_kaplansky_coverage.py --build
```

Or run `scripts/check_kaplansky.ps1 -Python <python-executable>`. The locally
available interpreter is `F:\repos\librarian\.venv\Scripts\python.exe`.

Full-book acceptance:

```powershell
python scripts/check_kaplansky_coverage.py --build --require-complete
```

This must fail while inventory, page review, source issues, or proofs remain
unfinished. A scaffold build with zero declarations is not theorem coverage.

The checker validates source identity, numbered headings, page references,
names, dependency references, review metadata, and the empty root README.
It reuses Landau's comment-aware placeholder scanner, direct alias check,
compiler checks, alias-equality checks, and transitive axiom audit. Book source
scans, build targets, and source fingerprints are scoped so each manifest
accounts for its own declarations without depending on unrelated work in
another book. Generated
audit files live in `.lake/kaplansky-coverage`; Landau retains `.lake/coverage`.
Every authored helper must be registered. Source fidelity and exhaustive
inventory remain human/source-review obligations, not compiler conclusions.

Landau regression checks remain:

```powershell
python scripts/test_coverage.py
python scripts/check_coverage.py --build
```
