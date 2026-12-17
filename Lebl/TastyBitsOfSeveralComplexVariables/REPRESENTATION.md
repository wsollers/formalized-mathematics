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
