# Build and coverage checks

Lean is pinned to `leanprover/lean4:v4.32.1`.
Mathlib is pinned to tag `v4.32.1`, commit
`520045ab14e26149ee970e2e617ca04b09bde5d6`, in `lakefile.lean` and
`lake-manifest.json`. Fetch precompiled artifacts with `lake exe cache get`;
do not compile Mathlib from source. Import only the specific Mathlib modules
needed by a Kaplansky file, never the umbrella `Mathlib` module.
The default Lake build includes Landau, Kaplansky and Halmos. Landau remains
free of Mathlib imports. `Kaplansky/PROMPT.md` governs the restart.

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
The Kaplansky checker also rejects `native_decide`, retained search tactics,
Landau imports, umbrella Mathlib imports and dependency cycles. It checks
that Landau remains free of Mathlib imports. Every authored helper must be registered. Source fidelity and exhaustive
inventory remain human/source-review obligations, not compiler conclusions.

Landau regression checks remain:

```powershell
python scripts/test_coverage.py
python scripts/check_coverage.py --build
```
