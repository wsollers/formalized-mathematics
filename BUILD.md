# Cascading builds

Install the pinned Lean/Lake toolchain with elan and put `lake` on PATH.
From the repository root, obtain the pinned Mathlib binaries with
`lake exe cache get` before the first build.

`lake build` builds the author roots listed in `lakefile.toml`. GitHub Actions
runs this command on pushes and pull requests unless CI is skipped.
For a single author, run e.g. `lake build Lebl`.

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
