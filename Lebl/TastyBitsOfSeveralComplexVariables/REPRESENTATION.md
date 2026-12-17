# Representation conventions

Use `Lebl.TastyBitsOfSeveralComplexVariables.Chapter00` for the introduction.
Source labels are retained; unnumbered records use PDF page and extracted line
(`p006_l05`). PascalCase abbreviations expose the same declarations. The
manifest counts source items rather than aliases or internal lemmas.

## §0.1

- `ℕ+` represents the positive integers. Degrees, powers, factorials and
  derivative orders include zero and use `ℕ`. `OrderedPowerSum` takes limits
  of inclusive initial segments, not unconditional sums at a possible endpoint.
  The interior Cauchy expansions have the stronger `HasSum` property.
- `ℂ`, `ℝ`, `ℤ`, `Complex.I`, `conj` and `‖·‖` use the standard structures.
  Coordinates identify the plane with a pair of reals, not an assertion
  that the product sup norm is Euclidean. `Domain` means open and connected
  (hence nonempty). Functions on open sets have ambient representatives;
  equations and differentiability are restricted to the indicated sets.
- Real coordinate smoothness uses both components and the recursive partials
  of `Lebl.BasicAnalysis2.Chapter08.Higher`. Its open-set criterion applied
  twice gives `ContDiffOn ℝ k`. Infinite order means all positive finite orders.
- `HolomorphicOn` is `DifferentiableOn ℂ` on an open set. In the difference
  quotient the nonzero complex increment tends to zero. `Dz` and `Dbar` combine
  the real differential on `1` and `I`. Criteria retain real differentiability;
  a default value of `fderiv` is not evidence that a derivative exists.
  `Dz^[k]` denotes iteration of the operator, not a scalar power.
- `DiffContOnCl` separates interior differentiability from continuity on the
  closure. `circleMap` traverses a positive circle; `(0,2π]` lists the points
  once, and `circleIntegral` uses the interval integral from 0 to 2π with
  the velocity factor. The disc specialization is not a substitute for the
  arbitrary Jordan boundary in Theorem 0.1.1.
- Attained extrema are `IsLUB` or `IsGLB` of images, without a totalized real
  supremum of an unbounded set. `HarmonicOnNhd` on an open plane set is real
  C² regularity plus the vanishing Hessian trace in directions `1` and `I`.
  The higher-dimensional contrast uses the finite coordinate model `ι → ℂ`
  and sums those two second directional derivatives for every axis. The
  product norm induces the usual finite-dimensional topology.
- Inner discs in the uniform estimate are closed. The largest inscribed
  radius and the supremum norm take values in `ℝ≥0∞`, allowing an entire
  function or an unbounded image. Real estimates use `.toReal` only after
  compactness and continuity supply a finite bound. The radius lower bound
  is stated as convergence with the same Taylor coefficients everywhere
  strictly inside the supremal radius, with no endpoint assertion.
- Differentiated Cauchy integrals keep the original contour and allow an
  off-center interior point. The proof transfers a derivative by integrating
  a quotient derivative along the circle. The final topology comparison
  uses convergence of arbitrary nets uniformly on each compact subset,
  including the zeroth derivative.

## Chapter01

Declarations use `Lebl.TastyBitsOfSeveralComplexVariables.Chapter01`.

### Coordinates and holomorphy (§§1.1–1.2)

- `Space n` is `Fin n → ℂ`, with coordinate numbers shifted down by one.
  Its norm is the maximum coordinate norm. Thus `Metric.ball` on this type
  gives equal-radius polydiscs, not Euclidean balls. `Radius n` requires
  every real radius to be strictly positive. `Polydisc` uses strict
  coordinate inequalities and `DistinguishedBoundary` requires equality
  in every coordinate. The full boundary and distinguished boundary use
  topological charts, not an assertion of smoothness at corners.
- `Hermitian` is linear in its first input. `EuclideanLength` is the
  square root of the sum of squared coordinate moduli; `euclid` changes
  to `EuclideanSpace ℂ (Fin n)` for its norm. `UnitBall` uses that length,
  whereas `UnitPolydisc` uses the product norm.
- `Holomorphic` on an open set requires local boundedness and complex
  differentiability in every coordinate, using `update` to form a slice.
  `joint` and `of_joint` connect this with complex Fréchet differentiability.
  The drafts do not use the open Hartogs claim to drop local boundedness.
  Closed-polydisc Cauchy formulas distinguish continuity on the closure
  from holomorphy inside. Each positive circle integral carries its own
  normalization; list order specifies iterated integration.
- `MultiIndex n` uses natural entries including zero. `Degree` is their
  sum, `MultiFactorial` the product of their factorials. `MixedPartial`
  folds coordinate derivatives along a word containing each index its
  prescribed number of times. Scalar monomials multiply the powers;
  division of vectors is coordinatewise and adding one increments every
  entry. `PowerSum` uses `HasSum` over the full index type. The convergence
  domain is the **interior** of the absolute convergence set.
- An unrestricted disc factor is `univ`. In `Laurent.region`, subtract
  the center first and specify a finite set of punctured coordinates.
  Coefficients are indexed by integer vectors and vanish at negative
  exponents in any unpunctured coordinate. Splitting a puncture uses an
  outer Cauchy integral and an inner integral in the inverse coordinate.
  `HasSumUniformlyOn` gives one coefficient array for all compact subsets.
- Analytic continuation allows different radii along the path and uses
  agreement of nearby representatives on overlaps. Endpoint comparison
  uses germs. The holomorphic ring uses restrictions to the open set,
  not arbitrary values outside it. The zero-product criterion alone is
  equivalent to preconnectedness; a nonzero ring also requires nonemptiness.
  Meromorphic data include a dense open set, locally dense nonvanishing
  denominators and cross multiplication. A pole is failure of extension,
  not merely a zero of a chosen denominator.

### Maps, extension and zero sets (§§1.3–1.6)

- Maps are holomorphic componentwise. Rows of the complex Jacobian index
  outputs and columns index inputs; the real differential is considered
  separately. `Biholomorphism` specifies both representatives, their
  mapping properties and both restricted inverse equations. Composition,
  equality and group operations are taken on the indicated domain.
- `Proper` is the compact-preimage definition for continuous maps.
  `properOn` intersects each ambient preimage with the source. A boundary
  limit argument keeps the codomain explicit. An analytic disc must be
  nonconstant; its image is distinct from the parametrization.
- `F^[k]` denotes iteration including the identity at zero. Homogeneity
  refers to simultaneous complex scaling. The leading iterate term is
  expressed by a limit on every complex ray; the uniqueness argument uses
  estimates on actual iterates. The disconnected jet counterexample is
  separate from the theorem on a bounded domain.
- `LocallyBoundedAcross U D f` is a bound near **each** point of `U`,
  restricted to the part in `D`. The extension theorem takes `D` to be
  the complement in a domain of the zeros of a nontrivial holomorphic
  function. Uniqueness is `EqOn` on the domain. The countable-slice
  argument allows relatively closed holes, not just isolated ones.
- `RegularPoint` specifies a local holomorphic graph in some coordinate;
  `GraphChart` drops the redundant coordinate and records inverse maps
  on relatively open patches. The Jacobian conjecture is a proposition
  about polynomial maps, not a general theorem.
- The Fatou–Bieberbach construction uses two opposite quadratic shears
  separated by scaling by `1/4`. On a small polydisc, the normalized
  iterates `4^k • F^[k] x` have a uniform quadratic remainder. Their
  limit provides local coordinates, extended to the union of all inverse
  images of a smaller polydisc. A second fixed point stays outside.
