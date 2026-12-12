# Build and verification

Lean is pinned to `leanprover/lean4:v4.32.1`; Mathlib v4.32.1 is pinned at
`520045ab14e26149ee970e2e617ca04b09bde5d6`. Use `lake exe cache get` for
Mathlib binaries. Do not change the dependency pin or build Mathlib from source.

From the repository root:

```powershell
./Abbott/build.ps1
python scripts/test_abbott_coverage.py
python scripts/check_abbott_coverage.py --build --source <external-page-cache.json>
```

Bash compilation: `bash ./Abbott/build.sh`. Author, book, and chapter entry
points cascade; `lake build Abbott` also builds the library. Use `-DryRun` or
`--dry-run` to preview the cascade. The chapter can be built independently at
`Abbott/UnderstandingAnalysis/Chapter01/build.ps1` (or `.sh`).

The PowerShell check wrapper accepts `-Source <external-page-cache.json>`.
Add `-RequireComplete`, or `--require-complete` to the Python checker, only
when requesting full-book acceptance. That mode requires complete source review,
all items verified, and no unresolved issues; it currently must fail.
Compilation alone is not full-book acceptance.

Reproduce the external extraction and regenerate the manifest:

```powershell
F:/repos/librarian/.venv/Scripts/python.exe scripts/read_abbott.py --librarian F:/repos/librarian --output <external-page-cache.json>
python scripts/inventory_abbott.py <external-page-cache.json>
```

The reader rejects output inside the repository. The generator preserves
curated additions, reviews, exclusions and page audits. Never hand-edit the
generated manifest. See SOURCE.md for the current external cache location.
Compiler output and axiom evidence go to `.lake/abbott-coverage/`;
`coverage/verification.json` is the checked checkpoint copy.
