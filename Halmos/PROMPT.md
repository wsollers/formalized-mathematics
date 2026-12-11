# Instructions for the Halmos agent — 10 December 2026

From William Sollers, the owner of this repository. Read all of this before
you do anything else. It replaces your current plan.

Where this file disagrees with `Halmos/NaiveSetTheory/REPRESENTATION.md`,
`PROGRESS.md`, `BUILD.md` or anything you decided earlier, **this file wins**.

## 1. The decision

Stop the current work. The Lean you have written for Halmos is withdrawn and
will be deleted (section 4).

The reason: you encoded first-order logic as Lean data (`Formula`,
`Derivation`, `Interpret`, `Soundness`) and you are proving Halmos's theorems
as derivation trees inside that encoding. That was not what was asked. The
result is 5 book items proved out of 858, and each proof is built by hand
with shifted variable numbers. It will not finish.

What is wanted instead: **every item of the book is an ordinary Lean
`theorem` or `def`, stated with Mathlib's definitions and proved with Lean's
own logic and Mathlib's lemmas and tactics.**

Two things you may have misread:

- **Mathlib is allowed here, and you are expected to use it.**
- `F:\repos\AdventuresInMathematics` forbids Mathlib for reasons of its own
  (it is a learner's project that builds everything by hand). **None of its
  rules apply to this repository.** The only thing shared with it is the
  Lean version, `leanprover/lean4:v4.32.1`. Do not read that project for
  guidance again.

What is given up, knowingly: a Lean theorem about Mathlib's objects shows the
statement is true in Lean's foundations. It does not show the statement is
derivable from Halmos's eight axioms alone. That is accepted. Do not try to
recover it.

## 2. What you keep: the extraction

Your source inventory is good and complete. Keep all of it and work from it.
Do not re-read the book to rebuild it.

| Keep | What it holds |
|---|---|
| `coverage/manifest.json`, `coverage/reviews.json`, `coverage/additions.json` | 858 items over all 25 sections: `id`, `kind`, source page and line, `summary` (the reviewed statement in English), `dependencies`, `readable_alias` |
| `coverage/exclusions.json` | 400 excluded candidates with reasons |
| `coverage/issues.json`, `DOMAIN_AUDIT.md` | the empty-set and domain corrections to the book's statements |
| `coverage/page_audits.json`, `coverage/page_reviews.json` | the 112 page audits |
| `SOURCE.md` | source identity and identifier policy |
| the external page cache named in `SOURCE.md` | page text and page images; it stays outside Git |
| `scripts/*halmos*` | reader, inventory generator, checker, tests |

The `summary` of each item is the statement to formalize. The corrections in
`DOMAIN_AUDIT.md` stand: where the book forgot "nonempty", the Lean statement
has the corrected hypothesis.

## 3. What is forbidden from now on

- Any type of formulas, terms, derivations or proofs-as-data. No `Formula`,
  no `Derivation`, no `Interpret`, no de Bruijn indices.
- Any claim of "derivable from the source axioms", and the bookkeeping for
  it: `statement_declaration`, `semantic_bridge`, `used_source_items`,
  `source_audit_declarations`, `UsedSources`. Remove these fields.
- Defining your own version of something Mathlib has: sets, subsets, pairs,
  relations, functions, families, orders, natural numbers, ordinals,
  cardinals, finiteness, countability.
- `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`.
- A proof search tactic left in a file (`exact?`, `apply?`, `simp?`,
  `aesop?`). Use them to find a proof, then paste what they report.
- Touching `Landau/`, `Kaplansky/`, `Landau.lean`, `Kaplansky.lean`, or any
  script that is not a Halmos script.
- Changing `lean-toolchain`.
- Putting book text, page images or the PDF in Git.

## 4. Step one: the purge (one commit, nothing else in it)

1. Finish or abandon whatever you have in progress. Do not start a new item.
2. Delete with `git rm -r`:
   - `Halmos/NaiveSetTheory/Foundation/`
   - every `Halmos/NaiveSetTheory/Section*/` directory
3. Replace the body of `Halmos/NaiveSetTheory.lean` with a module docstring
   only (no imports), so `lake build Halmos` still succeeds.
4. In the coverage records, using your generator and not by hand-editing
   generated files:
   - every item with status `verified` or `implemented` goes back to
     `inventoried`;
   - `lean_file` becomes `null` for every item;
   - the fields named in section 3 are removed;
   - `coverage/supporting.json` becomes empty;
   - `coverage/verification.json` is regenerated.
   Keep `id`, `kind`, `source`, `summary`, `dependencies`, `readable_alias`
   and `source_review` exactly as they are.
5. Rewrite `REPRESENTATION.md` to say what section 6 of this file says.
   Rewrite `PROGRESS.md`: zero items implemented, the purge and its date.
   Leave `DOMAIN_AUDIT.md` and `SOURCE.md` alone, apart from removing
   sentences that describe the deleted encoding.
6. Update the Halmos checker and its tests where they assumed the deleted
   fields. Keep every check that still makes sense (section 8).
7. Run `lake build` and the Halmos checker. Both must pass.
8. Commit with the message `Purge Halmos first-order encoding`.

The deleted Lean stays in Git history. You do not need it again.

## 5. Step two: add Mathlib (one commit)

The Kaplansky agent has the same instruction. **Look first.** If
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
5. Update `BUILD.md` (Halmos) to state the Mathlib pin. Commit with the
   message `Add pinned Mathlib dependency`.

Import the specific Mathlib modules a file needs. Do not `import Mathlib`.

## 6. Representation: the rule for every item

For each item, ask one question:

> Can the statement be written about subsets of one type `α` (or sets of
> such subsets), functions `α → β`, and relations on `α`?

**If yes — and this is most of the book — use Mathlib's typed vocabulary:**

| Halmos | Lean and Mathlib |
|---|---|
| a set `A` inside some universe | `A : Set α` |
| `x ∈ A`, `A ⊂ B` (Halmos's inclusion allows equality) | `x ∈ A`, `A ⊆ B` |
| `{x ∈ A : S(x)}` | `{x ∈ A \| p x}` |
| a collection of sets | `C : Set (Set α)`; `⋃₀ C`, `⋂₀ C` |
| `P(E)` | `𝒫 E` |
| complement relative to `E` | `E \ A` |
| ordered pair, Cartesian product | `(a, b) : α × β`, `A ×ˢ B` |
| relation from `X` to `Y` (a set of pairs) | `R : Set (α × β)`; domain `Prod.fst '' R`, range `Prod.snd '' R` |
| function | `f : α → β`; where the book needs a domain inside a larger set, `Set.MapsTo`, `Set.InjOn`, `Set.SurjOn`, `Set.BijOn`, `Set.restrict` |
| family `{A_i}` | `A : ι → Set α`; `⋃ i, A i`, `⋂ i, A i`, `Set.pi` |
| natural numbers and their arithmetic | `ℕ` |
| partial order, chain, bounds | `PartialOrder α`, `IsChain`, `upperBounds`, `IsLUB`, `IsGLB` |
| axiom of choice, Zorn | `Classical.choice`, `zorn_le` and its relatives |
| well ordering | `IsWellOrder`, `WellFoundedLT`, `WellOrderingRel` |
| ordinal numbers and arithmetic | `Ordinal` |
| equivalent sets, Schröder–Bernstein | `≃`, `Function.Embedding.schroeder_bernstein` |
| countable | `Set.Countable` (it includes finite, as Halmos's does) |
| cardinal numbers and arithmetic | `Cardinal`, `Cardinal.mk`, `Cardinal.ord` |

**If no — the statement is about sets as untyped objects, where a set, its
elements and the elements of those are all the same kind of thing — use
Mathlib's `ZFSet`** (`Mathlib.SetTheory.ZFC.*`). This applies to a short,
fixed list:

- the eight axioms themselves and the temporary "a set exists" assumption.
  Each becomes one theorem saying the axiom's statement holds for `ZFSet`
  (extension, specification as `ZFSet.sep`, pairing, unions, powers,
  infinity as `ZFSet.omega`, choice, substitution as `ZFSet.image`);
- "nothing contains everything" (section 2);
- the Kuratowski pair `{{a}, {a, b}}` and its characteristic property
  (`ZFSet.pair`, `ZFSet.pair_injective`);
- the successor `x⁺ = x ∪ {x}`, successor sets, `ω`, and the facts of
  sections 11 and 12 that are about `ω` as a set of sets (transitivity,
  `n ∉ n`, and so on);
- ordinals as sets in sections 19 and 20 where the statement is about
  membership (`ZFSet.IsOrdinal`); connect to `Ordinal` with
  `Ordinal.toZFSet` where that helps.

If you cannot decide, use the typed form and write one line of explanation
in the item's `representation_note` field. Do not stop to deliberate.

**When the book's definition differs from Mathlib's** (for example a function
as a set of pairs with a uniqueness condition): state the item with Mathlib's
definition, and add one bridge theorem proving that the book's wording is
equivalent to it. Do this once per notion, not once per item.

## 7. Each item

1. Take the next item in book order: section 1 first, and inside a section,
   page and line order. Its dependencies come before it.
2. Write one declaration:
   - a `kind` of `theorem`, `exercise` or `axiom` becomes a `theorem`;
   - a `definition` or `notation` becomes a `def`/`abbrev` **only if Mathlib
     has no such notion**. Otherwise write an `abbrev` pointing at the
     Mathlib notion, or record the Mathlib name and declare nothing;
   - a `metatheorem` (the three items about what the axioms can prove) is
     not formalized. Mark it `documented` with a sentence saying why.
3. Naming stays as you had it: the declaration is named from the item id
   (for example `theorem_P011L025`), in namespace
   `Halmos.NaiveSetTheory.SectionNN`, with the `readable_alias` as a direct
   `abbrev`. One file per section, or a few if the section is long:
   `Halmos/NaiveSetTheory/SectionNN/…`.
4. Prove it. **If Mathlib already has the result, the proof is one line
   citing it. That is the expected outcome, not a shortcut.** Record the
   Mathlib name in a new manifest field `mathlib_reference`.
5. If Mathlib does not have it, prove it with Mathlib's tactics (`simp`,
   `aesop`, `omega`, `tauto`, `ext`, `constructor`, `rcases`, `exact`).
6. An exercise that asks a question ("is it true that…", "when does…")
   becomes a theorem stating the answer.
7. Status goes to `verified` only after `lake build Halmos` and the checker
   both pass.

## 8. Checks that stay

- `lake build Halmos` succeeds.
- No forbidden word from section 3 in any Halmos Lean file.
- Every declaration's axioms are within `propext`, `Classical.choice`,
  `Quot.sound`. No `sorryAx`.
- Every item has its declaration and its alias, or a recorded Mathlib
  reference, or a `documented` reason.
- The dependency graph has no cycle.
- No file under `Landau/` imports Mathlib.

## 9. Pace and reporting

- Commit after each section, or sooner if a section is long. One section per
  commit message: `Halmos section NN: <title>`.
- After each commit update `PROGRESS.md` with one table: section, items,
  verified, cited from Mathlib, proved here, documented, open.
- Do not build new tooling. The reader, generator and checker exist.
- Do not rewrite an item's `summary` unless you find it wrong. If you do,
  record the reason in `coverage/issues.json`.
- If an item cannot be stated under section 6, or you believe a statement in
  the inventory is false, do not invent a workaround. Leave it
  `inventoried`, record the problem in `coverage/issues.json`, and go on to
  the next item.

## 10. Done

All 858 items are `verified` or `documented`, the checks in section 8 pass,
and `PROGRESS.md` says so with the final counts.
