# Cascading builds

Install the pinned Lean/Lake toolchain with elan and put `lake` on PATH.
From the repository root, obtain the pinned Mathlib binaries with
`lake exe cache get` before the first build.

`lake build` builds the default author roots listed in `lakefile.toml`. GitHub
Actions builds the same roots on pushes and pull requests unless CI is skipped.
It splits the roots across up to six jobs by module count. Lake resolves imports
between authors in each job.

All 20 author libraries (23 books) are in the default build. This includes
Kinsey, Laures, Wilansky, Vasudeva, OSearcoid and Copson. Check the Lean
workflow for compilation results. The books' progress notes track source coverage.

To keep a future draft available only by explicit target, list its author in
[draft-authors.txt](scripts/draft-authors.txt) and omit it from `defaultTargets`.
The root PowerShell and Bash scripts skip listed authors. To include the author,
remove its draft entry and add its library to `defaultTargets` in the same change.

Run `lake build Lebl Trench Hunter` to build the following six books together.
For a single book, pass its target to `lake build`.

| Book and coverage notes | Lake target |
|---|---|
| [Hunter, An Introduction to Real Analysis](Hunter/AnIntroductionToRealAnalysis/PROGRESS.md) | `Hunter.AnIntroductionToRealAnalysis` |
| [Lebl, Basic Analysis I](Lebl/BasicAnalysis1/PROGRESS.md) | `Lebl.BasicAnalysis1` |
| [Lebl, Basic Analysis II](Lebl/BasicAnalysis2/PROGRESS.md) | `Lebl.BasicAnalysis2` |
| [Lebl, Guide to Cultivating Complex Analysis](Lebl/GuideToCultivatingComplexAnalysis/PROGRESS.md) | `Lebl.GuideToCultivatingComplexAnalysis` |
| [Lebl, Tasty Bits of Several Complex Variables](Lebl/TastyBitsOfSeveralComplexVariables/PROGRESS.md) | `Lebl.TastyBitsOfSeveralComplexVariables` |
| [Trench, Introduction to Real Analysis](Trench/IntroductionToRealAnalysis/PROGRESS.md) | `Trench.IntroductionToRealAnalysis` |

The [Lean workflow](.github/workflows/lean.yml) first runs
`python scripts/check_build.py` (Python 3.11 or newer). This checks that
each non-draft author library is a default target, that its imports reach every
Lean module in its directory and that none import drafts. For Lebl, Trench, Hunter and Zorich it also checks
for proof placeholders, matches manifest declarations and aliases to their
files, reconciles open IDs with the issue lists and checks the links to
corrections and counterexamples. An open source record can indicate a
missing proof, an ambiguous statement or a false claim in the text.
The subsequent `lake build` checks the Lean proofs.

Where directories provide `build.ps1` and `build.sh`, the repository
entry point calls the author entry points;
authors call their books; books call their chapters, sections, and appendices.
Each directory builds its direct Lean modules after its children, then its sibling
aggregate module (such as `Halmos.lean`) where present. Aggregates handled by a
child are not built twice. Lake handles import dependencies
and incremental rebuilding. The root scripts pick up authors without their
own build scripts through their top-level aggregate modules. A failure stops the cascade.

| Scope | PowerShell | Bash |
|---|---|---|
| All authors | `./build.ps1` | `bash ./build.sh` |
| One author | `./Halmos/build.ps1` | `bash ./Halmos/build.sh` |
| One book | `./Halmos/NaiveSetTheory/build.ps1` | `bash ./Halmos/NaiveSetTheory/build.sh` |
| One section | `./Halmos/NaiveSetTheory/Section02/build.ps1` | `bash ./Halmos/NaiveSetTheory/Section02/build.sh` |

Scripts resolve paths relative to themselves, so they can also be invoked by
absolute path from another working directory. Use `-DryRun` in PowerShell or
`--dry-run` in Bash to list the Lake commands without building. Bash needs Bash
and the same Lean toolchain on its PATH (for example, Git Bash or a Linux shell).

The shared implementations live in `scripts/build-tree.ps1` and
`scripts/build-tree.sh`. Child entry points and direct `.lean` modules are
discovered automatically. For a new directory, copy the entry points from a
directory at the same depth, or adjust their relative path to `scripts/`.
Register new author libraries in `lakefile.toml` as usual.

These scripts compile Lean code. Source coverage and axiom audits remain separate;
see each book's `BUILD.md` and the existing `scripts/check*.ps1` entry points.
