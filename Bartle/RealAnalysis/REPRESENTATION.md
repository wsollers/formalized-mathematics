# Introduction to Real Analysis: conventions

The [source map](SOURCE.md) defines page and line coordinates. Book items
use a chapter namespace such as `Bartle.RealAnalysis.Chapter01`, source labels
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

## Chapter 2

- Use `Bartle.RealAnalysis.Chapter02` and Mathlib's ordered fields. The
  field laws are properties of `ℝ`. Rational reals are in the cast range
  of `ℚ`; `Irrational` excludes that range. Powers use natural exponents,
  except for negative powers (`ℤ`) and positive roots (`ℝ`). The common
  reduced-fraction proof detects a prime occurring exactly once. The
  intermediate field in Exercise 2.1.9 has explicit rational coefficients.
- Distances use `Real.dist_eq`, neighborhoods use `Metric.ball`, and
  sketches give exact loci, including the axes, endpoints and branches.
  `IsLUB` and `IsGLB` specify bounds without arbitrary defaults. Sets whose
  extremal values are taken are nonempty and bounded on the relevant side.
  This includes the two constituents in Exercise 2.3.9; boundedness of
  the union alone needs neither nonemptiness condition. Function domains
  can be types (use the subtype for a specified set). Independent sums
  use `Set.image2`; common-input sums use `Set.range`.
- The Archimedean proof uses the supremum of the positive natural image.
  Square and cube root constructions use a strict cut with nonnegative
  inputs and explicit small reciprocal perturbations. The rational cut
  distinguishes its real supremum from a rational least upper bound.
- Finite endpoints use `Ioo`, `Ico`, `Ioc`, `Icc`; infinite directions
  use rays or `univ`, never a real endpoint. For interval families and
  digit streams index `i : ℕ` denotes position `i+1`. The exclusion
  construction starts at depth zero with `[0,1]` and retains an outer
  quarter missing the current listed point. The second proof uses the
  decimal diagonal and excludes ambiguous tails.
- Fractional digits have type `ℕ → Fin b`. Prefix length `n` counts
  exactly `n` digits, including the first; zero gives the whole unit
  interval. `p060_l69` identifies the nested closed-interval convention
  with `Real.ofDigits`. `numeral` reads an integer prefix. `block b a m`
  repeats `a` at width `m`, and `word b p k a m` prepends `p` at width
  `k`, retaining leading zeros. Thus binary `block 2 1 2` repeats `01`.
  `p061_l45` uses `k` for the number of **preceding** digits. Remainder
  zero is a state; the initial numerator is state number zero. Decimal
  rationality applies to the given expansion, not just a preferred one.
  The integer part is separate; a negative sign applies to the whole
  magnitude. Four-decimal accuracy means a uniform absolute truncation
  error at most half of `10⁻⁴`, not a guarantee of identical rounding.

## Selected hints

Line numbers below are on the indicated hint PDF page. Each exercise
number refers to its `exercise_…` record and any matching `hint_…`
record. Repeated conclusions are counted once.

| Section | PDF | Exercise → lines |
|---|---:|---|
| 1.1 | 371 | 1 → 30; 2 → 32–34; 5(a) → 36, 54; 5(b) → 37; 7 → 38; 9(a) → 40; 9(b) → 42; 13 → 44–46; 15 → 48; 19 → 50–52; 20(a) → 58–59 |
| 1.2 | 371 | 1 → 69; 2 → 70; 4 → 72; 6 → 74; 8 → 76; 13 → 78; 16 → 80; 18 → 82 |
| 1.3 | 372 | 1 → 10; 2(b) → 12–16; 3(a) → 18; 3(b) → 20–21; 7 → 23–24; 9 → 26–27; 10(a) → 29; 10(c) → 31; 11 → 33–35; 12 → 37 |
| 2.1 | 372 | 1(a,c) → 57–58; 2(a,c) → 60–61; 3(a–d) → 63–64; 6 → 66; 7 → 68–69; 10(a) → 71; 13 → 72; 15(a) → 74–75; 16(a–d) → 77–78; 19 → 80; 20(a) → 81; 21(a) → 83–85; 22(a) → 87; 24(a) → 89–90 |
| 2.1 | 373 | 25 → 9–10; 26 → 11–13 |
| 2.2 | 373 | 1(a,b) → 27–29; 3 → 31–33; 6 → 35; 7 → 36; 8 → 37; 10 → 39; 11 → 40; 12(a,c) → 41; 13(a) → 43–44; 16(a) → 46; 17 → 48–49 |
| 2.3 | 373 | 1 → 53–54; 3 → 55; 4 → 56; 6 → 57; 9 → 58–61; 11 → 62 |
| 2.4 | 373 | 1 → 64–66; 2 → 67; 4(a) → 68–70 |
| 2.4 | 374 | 4(a) continued → 12–13; 5 → 15–18; 7 → 20–21; 9(a,b) → 23; 11 → 25–29; 13 → 31; 14 → 33–35; 17 → 37–38 |
| 2.5 | 374 | 2 → 49; 4 → 50; 5 → 52–53; 8 → 55; 10 → 57–61; 12 → 63; 13 → 64; 16 → 65; 17 → 66 |

The repeated set in the last sentence of the hint to 1.1.2 adds only a
reflexive equality; `theorem_1_1_4_b` proves both intended inclusions.
Exercise 1.1.9(b) uses `example_1_1_8_a_preimage`. The interleaving in the
hint to 1.3.9 is `example_1_3_7_c`; the exercise also treats overlap.
