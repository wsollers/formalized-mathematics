# Build and coverage verification

The pin `leanprover/lean4:v4.32.1` was read directly from
`F:\repos\AdventuresInMathematics\lean-toolchain` on 2026-12-10. The installed
compiler reports commit `f054605aea4b840552cca2e725580bffd1e1b704`.

No mathlib dependency is currently used. If introduced, it must be tested with
this toolchain and pinned by commit in the Lake configuration and manifest.
Do not change the Lean pin merely to accommodate a newer mathlib revision.

Run from the repository root, with Python 3.10 or newer and the pinned Lean
toolchain installed:

```powershell
lake build Landau
python scripts/test_coverage.py
python scripts/check_coverage.py --build
```

The combined command is `scripts/check.ps1`; `-Python` accepts an explicit
interpreter path. The locally tested interpreter is
`F:\repos\librarian\.venv\Scripts\python.exe`.

For full-book acceptance:

```powershell
python scripts/check_coverage.py --build --require-complete
```

This command passes for the completed main-text inventory: 134 reviewed pages,
592 mathematical source records, 24 documented conventions, and 289 checked
implementation helpers. It fails if any required page, disposition, declaration,
alias, or source issue is missing. A successful build alone does not establish
complete source coverage.

The checks validate numbered-heading coverage, unique identifiers and names,
source locations, review metadata, dependency references, the empty root README,
and the exact toolchain pin. They reject proof placeholders and custom `axiom`
commands in Lean code, ignoring nested comments and ordinary strings. Each
claimed implementation must have its numbered declaration and a direct `abbrev`
alias in its recorded source file. A generated Lean module imports the entry
point and checks both names, alias equality, and transitive axioms. Only Lean's
standard `propext`, `Classical.choice`, and `Quot.sound` are allowed; use of any
must be explained in the formalization's representation notes. Imported custom
axioms and `sorryAx` fail the audit.

Generated compiler logs and check modules live under `.lake/coverage` and are
not versioned. Its `verification.json` records per-constant transitive axioms and
Lean file hashes; a checked snapshot is kept in `coverage/verification.json`.
Supporting declarations are included in the compiler audit. Every explicitly
authored declaration must be registered, preventing an unused helper from
escaping verification.
Regression tests use temporary Lake projects under
`.lake/coverage-tests` to ensure genuine compiler failures for missing names,
placeholders, and invented axioms. These fixtures are not book formalizations.

The checks cannot determine whether a Lean proposition faithfully expresses the
source. That requires source review. They also cannot independently certify that the
unnumbered inventory is exhaustive; the completed page reviews supply that audit. Never promote status solely because a
heading detector found a number or a trivial proposition compiled.

Unnumbered notation and terminology may have `documented` status rather than a
Lean declaration. The checker requires the referenced documentation file, its
SHA-256 hash, and the exact item section; theorem, definition, and supporting
result records cannot use this exception. These records are counted separately
from proved declarations. Complete acceptance also rejects unresolved source
issues and requires review of every in-scope page. The explicit user scope
starts at printed page 1; front matter and index exclusions are recorded in
`coverage/scope.json`.

Page-audit evidence is stored in `coverage/page_reviews.json`; regenerating the
manifest checks its PDF identity, text hash, and source-item references. New items
on a reviewed page require updating its audit. The checker rejects a bare
`complete` page status without evidence, missing pages, and stale page hashes.
The regression suite currently has 24 tests. Component declarations of compound source definitions
must also be registered for compiler verification.
