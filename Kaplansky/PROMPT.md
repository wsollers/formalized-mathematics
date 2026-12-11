# Instructions for the Kaplansky agent — 10 December 2026

From William Sollers, the owner of this repository. Read all of this before
you do anything else. It replaces your current plan.

Where this file disagrees with
`Kaplansky/SetTheoryAndMetricSpaces/REPRESENTATION.md`, `PROGRESS.md`,
`BUILD.md` or anything you decided earlier, **this file wins**.

## 1. The decision

Stop the current work. The Lean you have written for Kaplansky is withdrawn
and will be deleted (section 4).

The reason: you built your own foundations — `SetOf α := α → Prop`,
`PartialOrderData`, your own `lattice`, `completeLattice`, chains,
antichains, finiteness by lists, positive integers, extended reals, and real
numbers borrowed from the Landau folder. That was not what was asked. After
4,300 lines none of the book's 79 numbered theorems is reached, and the
chapters ahead (cardinals, Zorn, well-ordering, metric spaces, completeness,
compactness, category) would each need another hand-built layer.

What is wanted instead: **every item of the book is an ordinary Lean
`theorem` or `def`, stated with Mathlib's definitions and proved with
Mathlib's lemmas and tactics.**

Two things you may have misread:

- **Mathlib is allowed here, and you are expected to use it.**
- `F:\repos\AdventuresInMathematics` forbids Mathlib for reasons of its own
  (it is a learner's project that builds everything by hand). **None of its
  rules apply to this repository.** The only thing shared with it is the
  Lean version, `leanprover/lean4:v4.32.1`. Do not read that project for
  guidance again.

## 2. What you keep: the extraction

Keep all of the source inventory and work from it.

| Keep | What it holds |
|---|---|
| `coverage/manifest.json`, `coverage/reviews.json`, `coverage/additions.json` | 669 items with `id`, `kind`, source page and line, proposed names |
| the 154 items of Sections 1.1–1.3 | reviewed: each has a `summary` (the statement in English) and `dependencies` |
| the 515 items of Sections 1.4–6.3 and Appendixes 1–3 | **located only**: page and line, no reviewed statement yet. This includes Theorems 1–79 and Lemmas 1–2 with their proposed aliases, 212 exercises and 187 prose candidates |
| `coverage/exclusions.json`, `coverage/issues.json`, `DOMAIN_AUDIT.md` | exclusions with reasons; the nonemptiness corrections, including those already settled for Theorems 68, 69 and 76 |
| `coverage/opening_audit.json`, `coverage/section1_3_audit.json`, `coverage/page_reviews.json` | the page and paragraph audits done so far |
| `SOURCE.md` | source identity and identifier policy |
| the external page cache named in `SOURCE.md` | page text and page images; it stays outside Git |
| `scripts/*kaplansky*` | reader, inventory generator, checker, tests |

For Sections 1.1–1.3 the `summary` is the statement to formalize. Do not
re-audit them. The corrections in `DOMAIN_AUDIT.md` stand: where the book
forgot "nonempty", the Lean statement has the corrected hypothesis.

For Section 1.4 onward the audit is still to be done, one section at a time,
just before that section is formalized (section 7).

## 3. What is forbidden from now on

- Defining your own version of anything Mathlib has. In particular no
  `SetOf`, no `PartialOrderData`, no own lattice, chain, antichain, bound,
  finite-set, countable-set, cardinal, ordinal, real-number, metric,
  sequence, limit, open-set, closed-set or compactness definition.
- Importing anything from `Landau/`. The real numbers are Mathlib's `ℝ`.
- `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`.
- A proof search tactic left in a file (`exact?`, `apply?`, `simp?`,
  `aesop?`). Use them to find a proof, then paste what they report.
- Touching `Landau/`, `Halmos/`, `Landau.lean`, `Halmos.lean`, or any script
  that is not a Kaplansky script.
- Changing `lean-toolchain`.
- Putting book text, page images or the PDF in Git.

## 4. Step one: the purge (one commit, nothing else in it)

1. Finish or abandon whatever you have in progress. Do not start a new item.
2. Delete with `git rm -r`:
   - `Kaplansky/SetTheoryAndMetricSpaces/Section1_1/`
   - `Kaplansky/SetTheoryAndMetricSpaces/Section1_2/`
   - `Kaplansky/SetTheoryAndMetricSpaces/Section1_3/` (the two `.svg`
     diagrams in it may be moved to
     `Kaplansky/SetTheoryAndMetricSpaces/figures/` and kept)
   - any other `Section*/` directory holding Lean
3. Replace the body of `Kaplansky/SetTheoryAndMetricSpaces.lean` with a
   module docstring only (no imports), so `lake build Kaplansky` still
   succeeds.
4. In the coverage records, using your generator and not by hand-editing
   generated files:
   - every item with status `verified` or `implemented` goes back to
     `inventoried`;
   - `lean_file` becomes `null` for every item;
   - `coverage/supporting.json` becomes empty;
   - `coverage/verification.json` is regenerated.
   Keep `id`, `kind`, `source`, `summary`, `dependencies`, `readable_alias`
   and `source_review` exactly as they are.
5. Rewrite `REPRESENTATION.md` to say what section 6 of this file says.
   Rewrite `PROGRESS.md`: zero items implemented, the purge and its date.
   In `SOURCE.md` remove the section "Real-number background provenance".
6. Run `lake build` and the Kaplansky checker. Both must pass.
7. Commit with the message `Purge Kaplansky hand-built foundations`.

The deleted Lean stays in Git history. For the few results Mathlib does not
have (section 7, item 6) you may read your old proof there for the idea of
the argument. Do not restore the old definitions.

## 5. Step two: add Mathlib (one commit)

The Halmos agent has the same instruction. **Look first.** If
`lakefile.toml` already has a `mathlib` requirement, do not change
`lakefile.toml` or `lake-manifest.json`; go to item 3.

1. Add to `lakefile.toml`:

   ```toml
   [[require]]
   name = "mathlib"
   git = "https://github.com/leanprover-community/mathlib4.git"
   rev = "v4.32.1"
   ```

2. Run `lake update mathlib`. The manifest must record Mathlib at commit
   `520045ab14e26149ee970e2e617ca04b09bde5d6`. If `lake update` changes
   `lean-toolchain`, restore it to `leanprover/lean4:v4.32.1`.
3. Run `lake exe cache get`. Do not compile Mathlib from source.
4. Confirm `lake build Landau` still succeeds and that no file under
   `Landau/` imports Mathlib. Landau stays free of Mathlib.
5. Update `BUILD.md` (Kaplansky) to state the Mathlib pin. Commit with the
   message `Add pinned Mathlib dependency`.

Import the specific Mathlib modules a file needs. Do not `import Mathlib`.

## 6. Representation: Mathlib's vocabulary

| Kaplansky | Lean and Mathlib |
|---|---|
| a set, inclusion (his `⊂` allows equality), proper inclusion | `A : Set α`, `A ⊆ B`, `A ⊂ B` |
| union, intersection, complement in `U`, power set | `∪`, `∩`, `U \ A`, `𝒫 A` |
| indexed union and intersection | `⋃ i, A i`, `⋂ i, A i` |
| partially ordered set | `[PartialOrder α]` |
| chain (a linearly ordered set); a chain inside a poset | `[LinearOrder α]`; `IsChain (· ≤ ·) S` |
| totally unordered subset | `IsAntichain (· ≤ ·) S` |
| upper bound, least upper bound, top, bottom | `upperBounds`, `IsLUB`, `IsGLB`, `IsTop`/`IsGreatest`, `IsBot`/`IsLeast` |
| lattice, complete, distributive, complemented, Boolean algebra | `Lattice`, `CompleteLattice`, `DistribLattice`, `ComplementedLattice`, `BooleanAlgebra` |
| "is a perfect replica of", isomorphic | `≃o` |
| function, one-to-one, onto, image, inverse image | `f : α → β`, `Function.Injective`, `Function.Surjective`, `f '' A`, `f ⁻¹' B` |
| relation, equivalence relation, Cartesian product | `α → α → Prop`, `Equivalence`/`Setoid`, `α × β`, `A ×ˢ B` |
| countable (includes finite) | `Set.Countable`, `Countable α` |
| finite, number of elements | `Set.Finite`, `Finset`, `Set.ncard` |
| cardinal number, `≤`, sum, product, power, `ℵ₀`, `c` | `Cardinal`, `Cardinal.mk`, `Cardinal.aleph0`, `Cardinal.continuum` |
| Zorn's lemma, axiom of choice | `zorn_le` and its relatives, `Classical.choice` |
| well-ordered set, ordinal number | `IsWellOrder`, `WellFoundedLT`, `Ordinal` |
| real numbers, rationals, positive integers | `ℝ`, `ℚ`, `ℕ+` or `{n : ℕ // 0 < n}` |
| reals with `±∞` | `EReal` |
| metric space, distance, open ball | `[MetricSpace α]`, `dist`, `Metric.ball` |
| open set, closed set, closure, interior | `IsOpen`, `IsClosed`, `closure`, `interior` |
| a sequence converges to `a` | `Filter.Tendsto u Filter.atTop (nhds a)` |
| Cauchy sequence, complete | `CauchySeq`, `CompleteSpace` |
| continuous, uniformly continuous, isometry, homeomorphism | `Continuous`, `UniformContinuous`, `Isometry`, `≃ₜ` |
| separable, dense | `TopologicalSpace.SeparableSpace`, `Dense` |
| compact, totally bounded | `IsCompact`/`CompactSpace`, `TotallyBounded` |
| diameter | `Metric.ediam`, with values in `ℝ≥0∞` (it is `0` on the empty set, as `DOMAIN_AUDIT.md` requires) |
| product metric (the maximum of the coordinate distances) | Mathlib's metric on `α × β`, which is that maximum |
| bounded continuous functions with the uniform metric | `BoundedContinuousFunction` |
| contraction, fixed point | `ContractingWith`, `Function.IsFixedPt` |
| nowhere dense, first category, Baire | `IsNowhereDense`, `IsMeagre`, `BaireSpace` |
| ring without assumed identity (Appendix 2), Boolean ring | `NonUnitalRing`, `BooleanRing` |

**Existence statements.** When the book says "every subset has a least upper
bound", state exactly that over `[PartialOrder α]`:
`∀ S : Set α, ∃ u, IsLUB S u`. Do not assume a `CompleteLattice` instance
when the theorem's point is to obtain one.

**When Kaplansky's definition differs from Mathlib's.** He defines a closed
set by sequences and treats compactness through sequences and limit points.
State each item with Mathlib's notion (`IsClosed`, `IsCompact`) and add one
bridge theorem per notion proving his wording equivalent in a metric space
(for example from `isSeqClosed_iff_isClosed`, and from
`UniformSpace.isCompact_iff_isSeqCompact`). Once per notion, not once per
item.

**Empty spaces.** Mathlib's `MetricSpace` allows the empty space. Keep it
allowed. Add `[Nonempty α]` or `S.Nonempty` only where `DOMAIN_AUDIT.md` or
a counterexample requires it, and record it there.

## 7. Each section, in book order

Start again at Section 1.1 and go forward: 1.1, 1.2, 1.3, 1.4, 1.5, 2.1, …,
6.3, then Appendixes 1, 2, 3.

1. **Audit, only if the section's items are still `located`.** Review the
   page images for that section as you did for 1.1–1.3: turn each candidate
   into a reviewed item with `kind`, `summary`, `dependencies` and alias, or
   an exclusion with a reason. Numbered theorems keep their numbers.
2. **Order inside a section:** definitions, then numbered theorems and
   lemmas, then the remaining claims and examples, then exercises.
3. **Write one declaration per item.**
   - A theorem, lemma, example claim or exercise becomes a `theorem`.
   - A definition becomes a `def`/`abbrev` **only if Mathlib has no such
     notion**. Otherwise write an `abbrev` pointing at the Mathlib notion, or
     record the Mathlib name and declare nothing.
   - An exercise that asks a question ("Is N complete?", "What can be said
     about A?") becomes a theorem stating the answer.
4. **Naming stays as planned:** `Section2_1.theorem_1` with its
   `readable_alias` as a direct `abbrev`; namespace
   `Kaplansky.SetTheoryAndMetricSpaces.SectionX_Y`; files under
   `Kaplansky/SetTheoryAndMetricSpaces/SectionX_Y/`.
5. **Prove it. If Mathlib already has the result, the proof is one line
   citing it. That is the expected outcome, not a shortcut.** Record the
   Mathlib name in a new manifest field `mathlib_reference`. Search Mathlib
   before proving anything by hand (`grep` in `.lake/packages/mathlib`,
   `exact?`, Loogle).
6. **If Mathlib does not have it, prove it here with Mathlib's definitions
   and tactics.** Known cases from Section 1.3:
   - Exercise 16 (a finite order of width `n` is a union of `n` chains):
     this Mathlib has no Dilworth theorem. State it with `IsChain`,
     `IsAntichain` and `Finset`/`Fintype`.
   - Exercises 7 and 8 (orders on four points, lattices on five points):
     state them for `PartialOrder (Fin 4)` and `Lattice` on five points up to
     `≃o`. Kernel `decide` on finite tables is allowed; `native_decide` is
     not. The generators under `tools/` may be adapted.
   - Exercises 14 and 15: search Mathlib first; prove here if absent.
7. Status goes to `verified` only after `lake build Kaplansky` and the
   checker both pass.
8. Commit: `Kaplansky section X.Y: <title>`.

## 8. Checks that stay

- `lake build Kaplansky` succeeds.
- No forbidden word from section 3 in any Kaplansky Lean file, and no
  `import Landau`.
- Every declaration's axioms are within `propext`, `Classical.choice`,
  `Quot.sound`. No `sorryAx`.
- Every reviewed item has its declaration and its alias, or a recorded
  Mathlib reference.
- The dependency graph has no cycle.
- No file under `Landau/` imports Mathlib.

## 9. Pace and reporting

- After each commit update `PROGRESS.md` with one table: section, items,
  verified, cited from Mathlib, proved here, open. Give the count of
  numbered theorems verified out of 79 on its own line.
- Do not build new tooling. The reader, generator and checker exist.
- A starred exercise that Mathlib does not have and that you cannot prove in
  a reasonable effort: leave it `inventoried`, say in `coverage/issues.json`
  what was tried, and go on. Do not let one exercise hold up a section's
  numbered theorems.
- If you believe a statement in the book is false as written, do not invent
  a workaround. Record the counterexample in `DOMAIN_AUDIT.md`, state the
  corrected version, and go on.

## 10. Done

Every section through 6.3 and the three appendixes is audited, Theorems 1–79
and Lemmas 1–2 are `verified`, every other reviewed item is `verified` or has
a recorded reason, and the checks in section 8 pass.
