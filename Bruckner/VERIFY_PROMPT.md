# Check and repair Bruckner, Chapters 2–13

In `formalized-mathematics`, compile the remaining chapters of *Elementary
Real Analysis*, repair the Lean errors you find, and commit the fixes.
Finish by checking that the entire Bruckner library builds together.

## Starting point

Work from the repository root. Read `BUILD.md` and the book's
`PROGRESS.md` and `REPRESENTATION.md` under `Bruckner/ElementaryRealAnalysis/`.
The no-compilation instruction in `Bruckner/PROMPT.md` was for the original
drafting pass. This is the separate verification pass. Run Lean and Lake
with the repository's pinned toolchain and Mathlib.

At commit `788997d`, Chapter 1 and Appendix A built together. Chapters 2–13
contained 705 unchecked modules. Check the current tree and progress record
before resuming. Preserve unrelated working changes and existing commits.

## Work through the chapters

1. Start at `Chapter02` and work through `Chapter13` in order. Run the chapter
   entry point so every file is checked, including files reached only through
   indirect imports. For Chapter 2, use either command below.

   ```powershell
   ./Bruckner/ElementaryRealAnalysis/Chapter02/build.ps1
   ```

   ```bash
   bash ./Bruckner/ElementaryRealAnalysis/Chapter02/build.sh
   ```

2. Fix the earliest failing dependency first. For a faster retry, build a
   single module, for example `lake build Bruckner.ElementaryRealAnalysis.Chapter02.Cauchy`.
   Check the pinned Mathlib declarations and the actual Lean goals. Rerun
   the full chapter after repairs. Resolve local warnings where practical.
3. Preserve the mathematical claims, hypotheses, domains, indexing, source
   IDs, readable aliases and requested proof methods. Keep the changes local.
   Never skip a file, weaken a theorem, add assumptions, suppress diagnostics
   or use `sorry`, `admit`, new axioms, `native_decide` or unsafe shortcuts.
   Keep the dependency pins and shared build scripts unchanged.
4. Use `#print axioms` on repaired theorems, including public results that
   depend on repaired private helpers. Investigate anything beyond
   `propext`, `Classical.choice` and `Quot.sound`. Keep scratch files and logs
   under `.lake/`.
5. Update the build status in the book's `PROGRESS.md`. Keep compilation
   separate from the source coverage table. An open claim stays open until
   the original statement is proved. If a fix would change the mathematics,
   record the exact declaration, diagnostic and obstacle. Continue with
   independent modules and revisit blocked dependencies.
6. After each successful chapter, review the diff, stage only your changes,
   run `git diff --cached --check` and commit the repairs and progress together.
   Use a message such as `Bruckner Chapter 02: repair and check sequence proofs`.
   Continue through Chapter 13. Leave commits local unless asked to push.

## Final checks and handoff

Run `./Bruckner/build.ps1` or `bash ./Bruckner/build.sh`, then
`lake build Bruckner`. Check that every book module is reachable from
`Bruckner.lean`, directly or transitively. Resolve any aggregate import or
declaration conflicts and rerun both checks. Commit any final repairs and
the current build status.

Report the chapters and module counts checked, the two final build results,
the scope and outcome of the axiom checks, and the commit hashes. For any
remaining failures, give the file, declaration, first actionable error and
command to reproduce it. State exactly what remains unchecked.
