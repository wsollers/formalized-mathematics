# Introduction to Real Analysis: conventions

The [source map](SOURCE.md) defines page and line coordinates. Book items
use the chapter namespace `Bartle.RealAnalysis.Chapter01`, source labels
or stable `pNNN_lNN` anchors, and direct readable aliases. Manifest
dependencies name other book records, including those used through helpers.
An open record points to its obstruction's module; its declaration and alias
are null. The [issues](coverage/issues.json) link the corrected statements.

## Chapter 1

- Use `Set`, subtypes and products. Diagrams are specified by exact
  membership tests, regions, projections or enumeration order. A graph
  with one output over **each** input determines a unique ordinary map
  (`p017_l10`). `graphOn`, `BijOn`, `InvOn` and explicit domain conditions
  keep excluded points out of rational and square-root formulas. A preimage
  needs no inverse map; the inverse of an injection acts on its range.
- Positive numbers use `ℕ+`, `Ici 1`, `Ioi 0` or an explicit lower bound.
  In a zero-based enumeration, position `i` represents label `i+1`;
  `p028_l46` and `p030_l09` give the finite and infinite shifts.
  `Fin 0` supplies the empty enumeration. `p028_l60` connects enumeration
  length to `Set.ncard` **with** finiteness. `definition_1_3_6_b` identifies
  finite-or-denumerable with Mathlib countability, including the empty set.
- Ordinary sums over `Finset.range n` begin with the term at label one;
  the geometric sum instead uses exponents zero through `n`. Divisibility
  involving subtraction uses integers, avoiding truncated subtraction.
  The averaging sequence ignores index zero. Its bound uses strong induction
  on the positive indices. The power-set count uses finite insertion
  induction, splitting off subsets containing the new element.
- The lattice rank first compares coordinate sums and then first coordinates.
  Both coordinates and ranks are shifted down by one. The positive rational
  list allows repetitions; the proof of denumerability uses countability
  and an infinite subset. `Set α` is the power set of a carrier `α`;
  `𝒫 S` denotes the subsets of an ambient set `S`.

## Selected hints

Line numbers below are on the indicated hint PDF page. Each exercise
number refers to its `exercise_1_…` record and any matching `hint_1_…`
record. Repeated conclusions are counted once.

| Section | PDF | Exercise → lines |
|---|---:|---|
| 1.1 | 371 | 1 → 30; 2 → 32–34; 5(a) → 36, 54; 5(b) → 37; 7 → 38; 9(a) → 40; 9(b) → 42; 13 → 44–46; 15 → 48; 19 → 50–52; 20(a) → 58–59 |
| 1.2 | 371 | 1 → 69; 2 → 70; 4 → 72; 6 → 74; 8 → 76; 13 → 78; 16 → 80; 18 → 82 |
| 1.3 | 372 | 1 → 10; 2(b) → 12–16; 3(a) → 18; 3(b) → 20–21; 7 → 23–24; 9 → 26–27; 10(a) → 29; 10(c) → 31; 11 → 33–35; 12 → 37 |

The repeated set in the last sentence of the hint to 1.1.2 adds only a
reflexive equality; `theorem_1_1_4_b` proves both intended inclusions.
Exercise 1.1.9(b) uses `example_1_1_8_a_preimage`. The interleaving in the
hint to 1.3.9 is `example_1_3_7_c`; the exercise also treats overlap.
