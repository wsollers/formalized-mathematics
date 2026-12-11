# Reproducible checks

Run from `F:\repos\formalized-mathematics` with Lean/Lake on PATH.
The pin is `leanprover/lean4:v4.32.1`, matching the inspected
`F:\repos\AdventuresInMathematics\lean-toolchain`.

```powershell
lake build Halmos
python scripts/test_halmos_coverage.py
python scripts/check_halmos_coverage.py --build
```

The coverage build checks the repository build, imports Halmos, checks every
claimed declaration and direct alias, and audits compiler-reported axioms.
The static scan includes Halmos files only and rejects proof placeholders,
unregistered helpers, and custom axioms. Incremental success is not full-book
acceptance. The acceptance command is:

```powershell
python scripts/check_halmos_coverage.py --build --require-complete
```

It must fail until the exhaustive inventory, all page audits, source issues,
and all implementation checks are complete. Compiler evidence is written to
`.lake/halmos-coverage/`; `coverage/verification.json` is a checkpoint copy.

Recreate external source retrieval and candidate metadata:

```powershell
python scripts/read_halmos.py --librarian F:\repos\librarian --output C:\external-cache\SRC-000486.json
python scripts/inventory_halmos.py C:\external-cache\SRC-000486.json
```

The first script rejects destinations within the repository. The second
preserves curated reviews, additions, exclusions, page audit evidence, and
supporting declaration records.
The library virtual environment at `F:\repos\librarian\.venv\Scripts\python.exe`
can run these commands. Keep the root README empty.
