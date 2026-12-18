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

## Chapter 2

- **Domains and limits.** Real-valued expressions use total Lean functions
  with separate natural domains. Domain membership, not the total value of
  a quotient, logarithm or root, controls admissibility. `Approaches D f F G`
  requires `D ∈ F` as well as `Tendsto f F G`: a full deleted neighborhood,
  side or tail is needed, not just some points of the domain. Use `𝓝[≠]`,
  `𝓝[<]`, `𝓝[>]`, `atBot` and `atTop` for the five approaches. Escape as
  an output is distinct from existence of a finite trace. Extended
  arithmetic uses `EReal` with the indeterminate cases excluded.
- **Envelopes and continuity.** `Bounds` gives both eventual bounds when
  using real `Filter.liminf` and `Filter.limsup`. The half-closed tail
  retains the moving endpoint. A family of intervals in `definition_2_2_3`
  uses `ContinuousOn` on each member. Included ends therefore test the
  inward trace. Continuity across a join and the existence of two finite
  traces are different requirements. The compact interval, uniformity,
  monotonicity and inverse arguments reuse Lebl’s `BasicAnalysis1`
  results when the domains and hypotheses agree.
- **Derivatives.** `HasDerivAt` records a finite derivative; extended
  derivatives use limits of `slope` instead. `segmentSlopes` and
  `segmentSlopeTraces` separate the two inward endpoint conditions from
  ordinary interior derivatives and continuity. `p082_l40` recursively
  requires lower orders in a neighborhood and the final derivative at the
  point itself. This avoids equating a value of `iteratedDeriv` with proof
  that the derivative exists. For 2.3.5 the positive degree is `n+1` in
  `corner n`. Multiplicities are positive counts on a finite set of roots.
- **Derivative ratios and powers.** `Side` allows a one-sided finite
  approach or either infinite tail. The ratio rule also permits an escaping
  denominator without assuming numerator escape. Its proof compares
  secant ratios at distinct arguments. The exponent computations use real
  powers with positive bases near the limit. In 2.4.45 the derivative ratio
  has a finite limit; the vanishing and growing alternatives are separate.
- **Taylor expansions.** `shiftedPolynomial` evaluates in powers of the
  displacement; `Polynomial.degree` gives bottom to zero. `jet` divides
  the derivative by its factorial, whereas `Four` stores the value and
  four unscaled derivatives. Substitution truncates by projecting again
  with `taylorWithinEval`. The endpoint version uses a tower `F k` on
  `uIoo a b` with traces through order `n` at `a`, and continuity of `F 0`
  on `uIcc a b`. Strictly intermediate witnesses require `a ≠ b`.
  Interpolation uses `n+1` distinct nodes in a `Finset`; evaluation at a
  node does not involve division by the vanishing product.
- **Differences.** Iterate `fwdDiff h`, starting with the identity at order
  zero. Quantitative estimates take `h > 0`. A pointwise majorant suffices
  for the interior derivatives; the supremum formulation for a positive
  number of steps uses nonemptiness and boundedness. The sampled endpoint
  values in central differences require continuity through both ends.

The `answer` and `hint` fields link exercises to the corresponding source
locations. A separate answer record denotes an independent generalization
or a disputed claim.
Open originals have no Lean declaration; `coverage/issues.json` links them
to witnesses and corrected statements. See `SOURCE.md` for attribution,
license and page conventions.
