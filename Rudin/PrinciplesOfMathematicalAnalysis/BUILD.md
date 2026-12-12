# Build

Use the repository's pinned Lean/Lake toolchain. From the repository root:

```powershell
./Rudin/build.ps1
./Rudin/PrinciplesOfMathematicalAnalysis/build.ps1
```

```bash
bash ./Rudin/build.sh
bash ./Rudin/PrinciplesOfMathematicalAnalysis/build.sh
```

The root build includes Rudin automatically. `lake build Rudin` also builds
the author library. Add `-DryRun` or `--dry-run` to preview cascading commands.

The Chapter 1 cascade builds `Introduction`, `OrderedSets`, `Bounds`, `Fields`,
`RealField`, `Decimals`, `ExtendedReals`, `ComplexNumbers`, `Schwarz`, `EuclideanSpaces`, `DedekindCuts`, `CutAddition`, `CutOrder`, `CutMultiplication`, `CutField`, `CutRationals`, `Exercises01`, `Exercises02`, `ExercisesGeometry`, and `WeakCuts`,
then the chapter aggregate.
Book and author aggregates follow.

```powershell
./Rudin/PrinciplesOfMathematicalAnalysis/Chapter01/build.ps1
./scripts/check_rudin.ps1 -Source <external-source-cache.json>
python -m unittest discover -s scripts -p test_rudin_coverage.py -v
```

Read and regenerate source metadata without storing source text in Git:

```powershell
python scripts/read_rudin.py --output <external-source-cache.json>
python scripts/inventory_rudin.py <external-source-cache.json>
```

The reader verifies the supplied PDF hash and reads the existing legacy OCR;
it does not repair Librarian or run ingestion. See `SOURCE.md` for provenance.

Cross-platform coverage command:

```bash
python scripts/check_rudin_coverage.py --source <external-source-cache.json> --build
```

This checks source accounting, declarations, aliases, dependency acyclicity,
proof policy and compiler-reported axioms. Logs and per-constant assumptions
are in `.lake/rudin-coverage/`. Entries become `verified` only after this check
passes for the current Lean files. An incremental pass is not a complete-book
acceptance result. Use `--require-complete` with `--source` and `--build` for
strict acceptance; this currently must fail because review and proofs remain.
