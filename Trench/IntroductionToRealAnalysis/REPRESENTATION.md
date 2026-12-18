# Introduction to Real Analysis: representation

The book root `Trench/IntroductionToRealAnalysis.lean` imports the individual
modules. Names in `coverage/manifest.json` are relative to
`Trench.IntroductionToRealAnalysis.ChapterNN`. Numbered items keep the source
labels, including exercise letters. Unnumbered IDs use the PDF page and
extraction line, e.g. `p016_l31`. PascalCase names are direct `abbrev`
aliases. Helper definitions and intermediate proof steps are not additional
source records. A conjunction can express several outputs of one part.

## Chapter 1

- **Fields and order.** Use Mathlib's fields and linear orders, with
  `IsStrictOrderedRing` for compatibility. The two-element field is `ZMod 2`.
  The properties of the reals and the Peano properties of their counting
  points are propositions about existing structures, not new assumptions.
  Rational and integer points of the line are ranges of the casts. The
  incomplete cut is considered both in `ℚ` and after embedding in `ℝ`.
- **Bounds.** Use `IsLUB` and `IsGLB` for order-theoretic bounds and
  `IsGreatest` and `IsLeast` for attained extrema. Real `sSup` and `sInf`
  describe endpoints on nonempty sets bounded on the relevant side.
  `UpperEndpoint` and `LowerEndpoint` return `EReal` and use the appropriate
  infinity when the bound is absent. Their total values on the empty set
  have no source interpretation. `IndeterminateForm` records excluded
  operations, not values inferred from Mathlib's total arithmetic.
  Pointwise `S + T` and `S - T` in §1.1 are distinct from `S \ T` in §1.3.
  The cut-to-completeness implication uses the boundary rule as a premise
  and constructs its partition from the upper bounds.
- **Indices.** Positive indices are constrained by `1 ≤ n` or represented by
  `i + 1` for `i : ℕ`. In particular `reciprocal i` has denominator `i + 1`.
  Index zero is retained for iterations starting there. Integer induction
  permits negative initial indices. Prime products use lists, so permutation
  retains multiplicities. The assignment problem uses `Fin n` in increasing
  order, with index zero for the first position.
- **Calculus and coefficients.** The moment in 1.2.18 uses an interval
  integral and the inductive evaluation of the complex beta integral,
  with real exponent greater than −1. The logarithmic primitives are
  differentiated locally on the positive half-line. Binomial coefficients
  use `Nat.choose` with a signed lower-index extension for the left edge;
  Mathlib's factorial identity inducts on the row using Pascal's recurrence.
  The sine identity is first proved without division.
- **Topology.** Ordinary inclusion allows equality. `𝓝 x` and `𝓝[≠] x`
  express neighborhoods and deleted neighborhoods; the radius tests relate
  them to real intervals. `derivedSet`, `frontier`, `closure`, `interior`,
  `isolated` and `Exterior` distinguish accumulation from membership.
  `profile` packages the five sets requested together in 1.3.11; `cuts`
  keeps the exterior separate from the complement of the interior.
  `DenseInside` uses ambient closure and includes the subset condition.
  An open cover is indexed, a subcover selects a `Finset` of indices, and
  the equivalence with closedness and boundedness is proved separately for
  the line and `EuclideanSpace ℝ (Fin n)`.

The `answer` field links exercises to the selected answers. A separate
answer record denotes an independent generalization or a disputed claim.
Open originals have no Lean declaration; `coverage/issues.json` links them
to witnesses and corrected statements. See `SOURCE.md` for attribution,
license and page conventions.
