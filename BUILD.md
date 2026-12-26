# Cascading builds

Install the pinned Lean/Lake toolchain with elan and put `lake` on PATH.
From the repository root, obtain the pinned Mathlib binaries with
`lake exe cache get` before the first build.

`lake build` discovers every top-level `.lean` file except [lakefile.lean](lakefile.lean)
as an author module. PowerShell, Bash and GitHub Actions include the same
authors, including drafts. GitHub Actions splits the authors across up to six
jobs by module count on pushes and pull requests unless CI is skipped.

## Adding an author

1. Choose a single identifier such as `NewAuthor`. Put the book modules under
   `NewAuthor/` and import the chapters from `NewAuthor/Book.lean`.
2. Create `NewAuthor.lean` at the repository root with `import NewAuthor.Book`.
   For additional books, add an import for each book to the same file.
3. Run `python scripts/check_build.py` to check the import tree and
   `lake build NewAuthor` to compile just that author.

The next default build picks up the new author automatically. No registration,
per-author build scripts or cache reset is required. Keep scratch files outside
the repository root. The books' progress notes track source coverage separately.

## Building selected books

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

## Books awaiting formalization

These targets build empty book modules. Each book directory also has
`build.ps1` and `build.sh` entry points.

| Book and progress notes | Lake target |
|---|---|
| [Ana Agore, A First Course in Category Theory](Agore/AFirstCourseInCategoryTheory/PROGRESS.md) | `Agore.AFirstCourseInCategoryTheory` |
| [Ludmila Bourchtein and Andrei Bourchtein, Theory of Infinite Sequences and Series](Bourchtein/TheoryOfInfiniteSequencesAndSeries/PROGRESS.md) | `Bourchtein.TheoryOfInfiniteSequencesAndSeries` |
| [Nicolas Bourbaki, Algebra I](Bourbaki/Algebra1/PROGRESS.md) | `Bourbaki.Algebra1` |
| [Nicolas Bourbaki, Theory of Sets](Bourbaki/TheoryOfSets/PROGRESS.md) | `Bourbaki.TheoryOfSets` |
| [George Grätzer, Lattice Theory: Foundation](Gratzer/LatticeTheoryFoundation/PROGRESS.md) | `Gratzer.LatticeTheoryFoundation` |
| [Paul R. Halmos, Measure Theory](Halmos/MeasureTheory/PROGRESS.md) | `Halmos.MeasureTheory` |
| [Serge Lang, Algebra](Lang/Algebra/PROGRESS.md) | `Lang.Algebra` |
| [Saunders Mac Lane, Categories for the Working Mathematician](MacLane/CategoriesForTheWorkingMathematician/PROGRESS.md) | `MacLane.CategoriesForTheWorkingMathematician` |
| [David Marker, Model Theory: An Introduction](Marker/ModelTheory/PROGRESS.md) | `Marker.ModelTheory` |
| [J. Michael Steele, The Cauchy–Schwarz Master Class](Steele/TheCauchySchwarzMasterClass/PROGRESS.md) | `Steele.TheCauchySchwarzMasterClass` |

Future work on [Bernd Schröder, Ordered Sets](Schroder/OrderedSets/PROGRESS.md)
continues in the existing `Schroder.OrderedSets` project. Its
[source record](Schroder/OrderedSets/SOURCE.md) matches the requested
426-page second edition.

## Build checks

The [Lean workflow](.github/workflows/lean.yml) first runs
`python scripts/check_build.py` (Python 3.11 or newer). It reports missing
author modules and checks that each author's imports reach every Lean module
in that directory. For Lebl, Trench, Hunter and Zorich it also checks
for proof placeholders, matches manifest declarations and aliases to their
files, reconciles open IDs with the issue lists and checks the links to
corrections and counterexamples. An open source record can indicate a
missing proof, an ambiguous statement or a false claim in the text.
The subsequent `lake build` checks the Lean proofs.

## Cascading scripts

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

These scripts compile Lean code. Source coverage and axiom audits remain separate;
see each book's `BUILD.md` and the existing `scripts/check*.ps1` entry points.
