# Build

Use the repository's pinned Lean/Lake toolchain. From the repository root:

```powershell
./Prawitz/build.ps1
./Prawitz/NaturalDeduction/build.ps1
```

```bash
bash ./Prawitz/build.sh
bash ./Prawitz/NaturalDeduction/build.sh
```

The root build includes Prawitz automatically. `lake build Prawitz` also builds
the author library. Add `-DryRun` or `--dry-run` to preview the cascading commands.

The book currently has no chapter implementations. As chapters are added, give
each a pair of build entry points and import its Lean modules in
`Prawitz/NaturalDeduction.lean`. A successful scaffold build is not evidence
of mathematical coverage.

Prawitz-specific bootstrap validation:

```powershell
./scripts/check_prawitz.ps1
python -m unittest discover -s scripts -p test_prawitz_coverage.py -v
```

```bash
python scripts/check_prawitz_coverage.py --build
```

The checker reuses the shared source-policy and compiler audit functions,
scoped to Prawitz. It currently validates only the explicitly source-blocked
scaffold. No mathematical declarations are permitted until the source and
source-specific inventory validation are established. Compiler audit output
is written to `.lake/prawitz-coverage/` and currently reports zero constants.

`./scripts/check_prawitz.ps1 -RequireComplete` (or Python's
`--build --require-complete`) must fail while source access is blocked.
Neither a successful bootstrap check nor an empty build establishes coverage.
