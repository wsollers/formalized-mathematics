# Instructions for the Bruckner agent — 13 December 2026

Formalize *Elementary Real Analysis* by Brian S. Thomson, Judith B. Bruckner
and Andrew M. Bruckner in Lean 4 under `Bruckner/ElementaryRealAnalysis/`.
Write ordinary Lean declarations with complete proofs using the repository's
pinned Mathlib. Start writing Lean with the first section and continue through
both volumes and Appendix A.

**Formalize only. Do not compile, elaborate or typecheck Lean.** This applies
to you and every agent you use, including during review and at the end. Do
not run Lean, Lake, build scripts, the Lean language server or any checker
that invokes them. You may read existing Lean and Mathlib source as text.
Leave verification for a separate pass. Never mark this work `verified`.

**Use as many agents as necessary.** Give each agent these instructions,
a specific chapter or section range and exclusive ownership of its files.
Keep independent sections moving in parallel. Agree on shared definitions,
names and imports before splitting dependent work. As coordinator, integrate
the results, resolve duplicate declarations and maintain the shared imports
and progress records. Reassign unfinished items as agents become available.

## 1. Source and scope

Use the [second edition (2008), landscape PDF](https://people.math.sc.edu/girardi/m5545/TBB-AllChapters-Landscape.pdf).
This copy has 1,013 pages and SHA-256
`4a843b932c0cb0bdc3e2532683ca2b89b2281110875e40db410c0af82a102b6d`.
Use one-based PDF pages and retain the printed page labels separately.

| Assignment | PDF pages | Coverage |
|---|---:|---|
| Volume I, Chapters 1–8 | 23–558 | Real numbers, sequences, sums, sets of reals, continuity, differentiation and integration |
| Volume II, Chapters 9–13 | 559–964 | Function sequences and series, power series, Euclidean spaces, multivariable differentiation and metric spaces |
| Appendix A | 965–991 | Sets, functions, proof methods, induction and quantifiers |

Include definitions, axioms, theorems, lemmas, corollaries, examples,
counterexamples, substantive claims in prose, every exercise and subpart,
and the challenging problems. Read the chapter notes alongside the items
they discuss. Link hints and solutions to the original item and capture
any independent claims. Use the front matter and index for navigation.
Keep the PDF, page images and extracted text outside Git.

## 2. Work one section at a time

1. Review the rendered pages for your section, including continuations on
   adjacent pages. Check formulas, strict inequalities, indices and diagrams
   against the images. Preserve the book's labels and paraphrase each claim.
2. Write the declarations in dependency order. Turn each exercise question
   into a theorem giving the answer. For a counterexample, provide the
   witness and prove both the hypotheses and the failure of the conclusion.
   Respect any requested construction or restriction on the proof.
3. Search the pinned Mathlib sources first. If a lemma gives the result,
   cite it directly in the proof and record its name. Otherwise write the
   proof with Mathlib's lemmas and tactics. Import only the modules needed.
4. Reuse existing definitions. Give a direct `abbrev` or record the Mathlib
   reference for identical notions. When the book uses a different
   characterization, prove the equivalence once under the right hypotheses.
   Define a new notion only when the book needs one missing from Mathlib.
5. If an item is false as printed, record the obstruction or counterexample
   and keep the original open. Label any corrected theorem separately and
   explain the changed assumptions. If a proof remains unfinished, record
   the precise gap, continue with independent work and revisit it.

## 3. Representation

| Book convention | Lean and Mathlib |
|---|---|
| Number systems and field axioms | Use `ℕ`, `ℤ`, `ℚ`, `ℝ` and standard algebraic structures. Prove the stated axioms as properties. |
| Counting from 1 | Use `ℕ+` or shift the index explicitly. Preserve the first term of each sum and sequence. |
| Bounds and extrema | Use `IsLUB`, `IsGLB`, `IsGreatest`, `IsLeast`. Check nonemptiness and boundedness when using `sSup` or `sInf`. |
| Sequences and sets | Use `Filter.Tendsto`, `CauchySeq` and `Set.Countable`, including the empty set in Definition 2.5. |
| Definitions 2.24–2.27 | Increasing and decreasing use `StrictMono` and `StrictAnti`. Nondecreasing and nonincreasing use `Monotone` and `Antitone`. |
| Chapter 3 | Use `HasSum` for unordered sums. Express ordered convergence by limits of finite partial sums so conditionally convergent series are included. |
| Limits, continuity and derivatives | Preserve the domain, puncture, side and endpoints using the appropriate filters, `ContinuousWithinAt` and `HasDerivWithinAt`. |
| Chapter 8 | Distinguish Cauchy's methods, ordinary Riemann sums, improper limits and the gauge in Definition 8.30. Prove the required bridge before using an interval integral. |
| Chapters 9–10 | Distinguish pointwise convergence from `TendstoUniformlyOn`. Retain the domain and check endpoints of power series separately. |
| Chapters 11–13 | Use `EuclideanSpace ℝ (Fin n)` for the Euclidean norm, `HasFDerivAt` for total derivatives and `[MetricSpace α]` for general metric spaces. |

For example, Example 1.8 on PDF page 34 needs both the absence of a maximum
of `Set.Ioo (0 : ℝ) 1` and the fact that its least upper bound is 1. A proof
of boundedness alone leaves the example unfinished.

## 4. Files and names

- Write focused modules in `Bruckner/ElementaryRealAnalysis/Chapter01/`
  through `Chapter13/` and `AppendixA/`. Use the matching namespace, such
  as `Bruckner.ElementaryRealAnalysis.Chapter01`. The coordinator maintains
  `Bruckner/ElementaryRealAnalysis.lean` and `Bruckner.lean` as import lists.
- Derive names from the source, for example `example_1_8` and
  `exercise_1_3_2_a`. For unnumbered claims use a stable PDF page and line
  ID. Give each declaration a readable PascalCase alias as a direct `abbrev`.
- Keep a short `SOURCE.md`, `REPRESENTATION.md` and `PROGRESS.md` in the book
  directory. Record items in `coverage/manifest.json` with ID, kind, source
  span, summary, dependencies, Lean file, declaration, readable alias,
  Mathlib reference where applicable and status. Keep helpers separate from
  book items. Record gaps in `coverage/issues.json` and exclusions with reasons.
- Leave other authors, shared scripts, the toolchain, Lake configuration and
  dependency pins alone. Do not build new tooling or reimplement foundations.

## 5. Review and handoff

Review the source and proof text without running Lean. Check for missing
subparts, changed hypotheses, duplicate names, import cycles and unresolved
dependencies. Do not use `sorry`, `admit`, `sorryAx`, `axiom`, `native_decide`,
`unsafe`, `implemented_by` or unfinished search tactics such as `exact?`.
Never assume the result to be proved.

Report progress by chapter. Count complete proof scripts as `implemented`
(uncompiled), reused definitions as `referenced` and unresolved items as
`open`. Give the next source location and list remaining gaps. Keep going
through Appendix A. Finish with a coverage summary that explicitly says
**Lean was not run and the proofs remain unverified**.
