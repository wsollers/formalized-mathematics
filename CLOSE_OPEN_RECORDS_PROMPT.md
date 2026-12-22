# Close open records in completed mathematics books

Work in `wsollers/formalized-mathematics` on `main`. Close the remaining
open records in completed books, one source record at a time. Preserve the
author's mathematical intent, proof strategy and order of development.
Push each fix separately and verify it through GitHub Actions. **Do not
compile Lean locally.**

## Find the work

1. Check the working tree, preserve unrelated changes and fast-forward
   from `origin/main`. Read `BUILD.md` and `lakefile.lean`. All authors enter
   the default build automatically. Check the book's progress notes and
   work only on fully submitted books. Leave Kinsey, drafts and incoming material alone.
   Do not edit, import, build or enable them.
2. For each eligible book, inspect `<Author>/<Book>/coverage/manifest.json`.
   This is the source inventory. Find open entries by ID and read their
   source locations, statements, dependencies, intended Lean files and
   reasons for remaining open. Some manifests are arrays, others store
   records under `items` and may include `source_issues`.
3. Cross-check `<Author>/<Book>/coverage/issues.json` where present.
   Some books use an `open` list, others keep a history of issues with
   individual statuses. Preserve resolved history, exclusions, corrections
   and counterexample links. Read the book's `PROGRESS.md` for chapter
   totals and context. `ANALYSIS-REMAINING-WORK.md` summarizes Bartle,
   Bridger, Tao and Zorich only. Recalculate counts from the current files.
4. Prioritize missing arguments that unlock later proofs. Follow the
   book's dependency order. Distinguish proof gaps from source defects,
   ambiguous readings, false claims and unresolved research questions.

## Reconstruct the mathematics

- Use `LIBRARIAN.md`, the book's `SOURCE.md` and `REPRESENTATION.md` where
  available, and the cited edition. Read the original passage, nearby
  definitions, earlier results, proof, hints and any errata. Inspect the
  page image when OCR could change the mathematics. Preserve printed and
  PDF page numbers, line spans and source IDs.
- Keep the original statement, hypotheses, quantifiers, scope and role
  as a theorem, example, exercise or claim. Follow the author's construction,
  intermediate steps and dependencies. Respect constructive restrictions
  and the conventions in force at that point in the book.
- When the author omits a proof, supply one using the book's preceding
  techniques and hints. Identify it as a supplied proof. Explain any
  necessary departure from the printed argument. Use Mathlib for supporting
  facts and Lean infrastructure. Avoid bypassing the author's argument
  with a library theorem that already proves the central result.
- Never weaken a conclusion, add an unstated assumption, assume the result,
  introduce an axiom or leave a proof placeholder. If a printed argument
  fails, investigate whether its conclusion still follows. If the original
  reading cannot be established, keep it open, document the precise reason
  and link any separately proved correction or counterexample. Continue
  to the next actionable record.

## Write for a reader following the book

- Make each coverage summary understandable on its own. State the result
  in a complete sentence, then give the key reason it holds. Use the
  author's terminology. Keep IDs, file paths and dependency lists in
  their dedicated fields. Preserve the book's JSON layout.
- In an open issue, say what has been proved, which step remains and why.
  In progress notes, distinguish a new proof from an existing proof that
  was extracted or linked to a deferred claim. Refer to the result by
  its mathematical name and book location alongside its record ID.
- In Lean, keep familiar mathematical symbols such as `U`, `z` and `ε`.
  Give hypotheses, witnesses and intermediate conclusions meaningful
  names such as `pointOutside`, `surroundingCycle`, `windingOne` and
  `windingZero`. Use named intermediate steps where a reader would
  otherwise have to unpack a chain of projections. Add a short comment
  when the reason for a construction is easy to miss.

For example, a reader should be able to follow Lebl's argument for
`p102_l66` from the summary alone.

> The complement of a simply connected planar domain in the Riemann sphere
> is connected. If it were disconnected, the construction in §6.3.3 would
> give a cycle in the domain with winding number one around a point outside
> the domain. Simple connectivity forces that winding number to be zero.

## Submit and verify each fix

1. Implement the proof and necessary helpers in the appropriate book.
   Connect new modules to its regular import chain. Update the existing
   manifest entry, declaration, alias, dependencies, Mathlib references
   and source notes according to that book's conventions. Reconcile the
   issue register and refresh `PROGRESS.md` and any applicable summary.
   Keep the original ID. Treat the fix as pending until CI succeeds.
2. Review the diff. Local text searches, JSON checks, `git diff --check`
   and `python scripts/check_build.py` are allowed. Do not run `lean`,
   `lake`, local build scripts or local Lean diagnostics. Use CI for all
   elaboration, compilation and proof verification.
3. Stage only this record's proof, helpers, imports and tracking updates.
   Commit with the author, book and record ID. Push to `origin/main`
   immediately. Do not batch unrelated fixes, skip CI or force-push.
   If the remote advances, preserve incoming work and integrate it safely.
4. Record the pushed commit SHA. Find the **Lean build** push run from
   `.github/workflows/lean.yml` for that exact SHA. Monitor the coverage
   check and every author build job to completion. A successful push,
   a green coverage check or a passing run for another SHA is insufficient.
5. If CI fails, inspect the failing job logs, correct the cause, push a
   focused follow-up commit and verify its exact SHA. Rerun transient
   infrastructure failures as appropriate. Never bypass checks or remove
   imports to get green. If a fix cannot be completed, restore the last
   passing state for that fix alone, keep the record open and verify the
   recovery push. Report any external blocker honestly.
6. Count the record as closed only after the full workflow succeeds.
   Then repeat for the next record. Continue until all actionable records
   are addressed or a genuine blocker prevents further work.

Report each record ID, the author's method or supplied proof, any material
deviation, the commit and the successful CI run link. Finish with updated
open counts by book and specific reasons for records that remain open.
