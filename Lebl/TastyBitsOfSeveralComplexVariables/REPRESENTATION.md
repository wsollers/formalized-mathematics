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
- For real coordinate smoothness, `RealPartials.regular` starts with
  continuity. Each further order requires an actual derivative along
  each coordinate line, with that derivative satisfying the previous
  order. Applying the criterion on open sets to the real and imaginary
  components gives `ContDiffOn ℝ k`. Infinite order means all positive
  finite orders.
- `HolomorphicOn` is `DifferentiableOn ℂ` on an open set. In the difference
  quotient the nonzero complex increment tends to zero. `Dz` and `Dbar` combine
  the real differential on `1` and `I`. Criteria retain real differentiability;
  a default value of `fderiv` is not evidence that a derivative exists.
  `Dz^[k]` denotes iteration of the operator, not a scalar power.
- `DiffContOnCl` separates interior differentiability from continuity on the
  closure. `circleMap` traverses a positive circle; `(0,2π]` lists the points
  once, and `circleIntegral` uses the interval integral from 0 to 2π with
  the velocity factor. For the general boundary in Theorem 0.1.1,
  Appendix B’s piecewise regular path has trace equal to the frontier.
  Positive orientation means index one on the bounded side as on p. 205.
  The proof derives the exterior index and uses no extension of
  holomorphy beyond the domain.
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
  The separate proof of Hartogs’s theorem (`p014_l45`) deduces this
  local bound from the coordinate derivatives alone. It uses §2.4
  after the original definition and its consequences are available.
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

## Chapter02

Declarations use `Lebl.TastyBitsOfSeveralComplexVariables.Chapter02`.

### Extension and boundary geometry (§§2.1–2.3)

- `patch U W V` uses one nonempty open `V ⊆ U ∩ W` common to all the
  functions on `U`; each has its own holomorphic representative on the
  domain `W`. `DomainOfHolomorphy` forces every such `W` to lie in `U`.
  `ExtendsTo U W f` instead requires inclusion `U ⊆ W` and agreement on
  **all** of `U`. No connectedness of an arbitrary overlap is presumed.
- `HartogsFigure` splits the coordinates by a set of indices. The outer
  arm imposes a lower bound on every selected modulus, the inner arm
  an upper bound on every remaining one. Both arms lie in the unit
  polydisc. `HartogsProductIntegral` takes any repetition-free list of
  the selected indices in the iterated kernel of Chapter 1. The radius
  bound in `innerProductBox` applies to those indices alone. Agreement
  with the data follows first on the thin arm and then on each
  transverse fibre by uniqueness. Taking all admissible radii covers
  the entire unit polydisc.
- The example and counterexample for Exercise 2.1.12(b) test invariance
  by cross multiplication, including on the pole set. The rationality
  proof needs equality only for nonzero rescalings where both quotients
  are defined. The original denominator is nonzero on a dense open set
  as in the definition on p. 27. The polynomial pair gives the same
  quotient on a common dense open set and satisfies the cross-multiplied
  identity everywhere in the given set. Polynomiality of each original
  factor would require agreement there with a multivariate polynomial.
- In `ExtendAcrossRealPlane`, translate to the point of the real plane
  and use the polynomial map (z, w) ↦ (z, i(z² + 1/4 + w/2)).
  Its inverse takes the origin to (0, −1/2). For real z the second
  image coordinate has positive imaginary part when |z| > 3/4
  in the bidisc or when |w| < 1/4.
- `GeometricConvexity` uses ordinary real segments. Boundary curvature
  is a separate test on the kernel of the real differential. `DefiningFunction`
  is a regular local equation, not just a function vanishing on the set.
  `BoundaryClass` also requires an open interior and the local signs
  negative inside, positive off the closure. `SmoothBoundary` uses `∞`.
  The strict real and Levi domain tests additionally require boundedness.
- The local graph over the coordinates other than `i` uses the index
  type `{j // j ≠ i}`. The transverse projection in the flattened
  chart gives a smooth quotient on one neighborhood, including its
  values on the hypersurface. All point derivations act on the
  submodule of smooth functions. Their linear extensions are only
  used to distribute over finite sums.
- For the second fundamental form we pair the derivative of the
  outward unit normal with the second tangent vector. Reversing
  the normal reverses that sign. The radial quartic graph uses
  `(ℝ × ℝ) × ℝ` with the last entry as height.
- In `ComplexifiedFibre` a pair `(u,v)` represents the real and formal
  imaginary parts of a tangent vector. In §2.3 (p. 62, lines 62–106),
  `fibreCoefficients` groups these parts separately for each x and y
  coordinate. `ComplexifiedTangentBasis` proves that complex scaling
  of those coefficients gives the formal scalar action on the pair.
  In particular, multiplication by the formal imaginary unit sends
  `(u,v)` to `(-v,u)`. The two copies of the coordinate basis give
  dimension 2n, and `wirtingerCoordinates` evaluates the forms of p. 16.
  With `J v = I • v`, the two types are
  `(v, -J v)` and `(v, J v)`; `anti = false` denotes the first. A complex
  tangent requires both `v` and `J v` in the real kernel.
  In §2.3 (p. 64, lines 103–132), `HypersurfaceTypeSplitting` realizes the
  two tangent types as intersections of complex subspaces with the kernel
  of `complexDefiningDifferential`. Choose `N` with `dr(N) = 1` and
  `dr(JN) = 0`. The difference of the two lifts of `N` is `(0, −2 JN)`,
  so the extra complex line is generated by the real tangent direction `JN`.
  In Proposition 2.3.3 the ambient dimension is written as n + 1.
  A complex linear equivalence from `Space n × ℂ` is unitary when it
  preserves the sum of the squared Euclidean lengths of the two factors.
  The common direction space `H` parametrizes each tangent type, with
  conjugate-linear parametrization for the second. The complex normal
  line `B` contains the last real axis. Among pairs of vectors in `B`,
  exactly the formal complex multiples of that real axis are tangent.
  In the graph calculation on p. 69 the ambient space is `Space n × ℂ`,
  with n horizontal coordinates and one vertical coordinate. The
  graph function takes the horizontal vector and the real part of
  the last coordinate. Its zero differential at the origin expresses
  the absence of a linear term in the normalized graph.
  Exercise 2.3.17 uses a pair `(z,w) : ℂ × ℂ`. In parts (b) and (c)
  `graphLeviSigns` records the classification by one real quantity.
  Its sign is positive at strong points, zero at weak points and
  negative where the boundary fails the pseudoconvexity test.
  The Hermitian extension conjugates its first argument. The complex Hessian divides
  the first-type pairing by four, so its diagonal is the sum of the real
  Hessian on `v` and `J v`, divided by four. The Levi form restricts
  that diagonal to complex tangents.
- For the full Hessians on p. 67, the columns of the change of basis
  are the scaled type vectors. The real matrix uses complex entries
  with zero imaginary part so that the same scalar field works for
  both bases. For Hermitian matrices `hessianInertia` takes the sign
  of the real part of every characteristic root with multiplicity.
  The counts of 1, −1 and 0 are the three inertia indices.
- For the complex linear substitution on p. 68, `typeCoordinates`
  gives the coefficients in the two Wirtinger types. The matrix
  `Aᴴᵀ` is the entrywise conjugate of `A`. The pullback of the full
  form is evaluated on arbitrary pairs of complexified vectors,
  retaining all four blocks. For the mixed block the three counts
  use the indices of the real eigenvalues of its Hermitian matrix,
  including repetitions. Invertibility is used only for the counts.
- For (2.2) on p. 74, `quadraticExpansion` places the conjugated
  vector first in the mixed term. Its two pure matrices act on z
  and its conjugate respectively, with no implicit conjugation in
  Lean's dot product. The reality condition says the imaginary
  part is zero at every vector.
- In Lemma 2.3.9 (p. 73), `G` sends the original point to zero and
  `P` parametrizes the original neighborhood. Both compositions
  agree with the identity locally. The complex dimension is n + 1.
  The matrix of the Levi form uses the horizontal columns of `F`,
  before the nonlinear changes. In `signedSquares` the positive
  and negative index sets have sizes α and β. Permuting these
  sets into consecutive blocks recovers Lebl’s displayed order.
  Eigenvalues of zero contribute no term to the two sums.
- Narasimhan’s lemma (p. 75) uses coordinates from the new patch
  to the original one. Convexity concerns the pulled-back defining
  equation on this patch. The artificial edges of the patch carry
  no boundary regularity assumptions. Write a real tangent as
  `v = u + t w`, where `u` is complex tangent and `dr(iw) = 1`.
  The quadratic correction makes the real Hessian on `v` equal
  to twice the sum of the Levi form on `u` and the real square `t²`.
- For the discs on p. 76, the line coordinate multiplies the selected
  complex tangent. The transverse coordinate multiplies a real inward
  vector `w` with `dr(w) = −1`. This absorbs the factor `i` in the
  printed displacement. Thus the transverse closed disc has center
  `s` and radius `s`. Thickening allows perturbations in every ambient
  coordinate, uniformly over the entire rim and translated disc.
  In `figureMap` the radii on the contact and transverse axes are
  `R + ε` and `s + ε`. Each remaining axis has radius `ε`. The two
  arms on p. 76 use just the contact and transverse inequalities.
  They contain the standard figure from p. 49 with thresholds
  `(R − ε)/(R + ε)` and `ε/(s + ε)`, with the same filled polydisc.
- `false` tests nonnegativity, `true` strict positivity on nonzero
  directions. A weak point passes only the former. `leviIndex` uses the
  maximal complex dimensions of negative and positive definite subspaces
  and of the radical (not the largest isotropic subspace). Differentiating
  minors of the two normal covectors along the boundary gives a common
  positive scale on tangent pairs without requiring smooth division.

### Comparison, pseudoconvexity and hulls (§§2.4–2.6)

- Harmonicity is real, with the orthonormal Hessian trace. `Subharmonic`
  allows `⊥` but rules out `⊤` on the given set. It requires upper
  semicontinuity and comparison on every closed ball contained there
  against continuous data harmonic in its interior. `Plurisubharmonic`
  uses the full preimage of the set on each parametrized complex line.
  The log modulus at zero is `⊥`, not the totalized real logarithm.
- In the spherical Poisson formula on p. 80, `Spherical.surface` is
  the surface measure of the unit sphere divided by its total area.
  In real dimension d the density at u and boundary point y is
  (1−‖u‖²)/‖u−y‖ᵈ. For the ball of center a and radius r, use
  u = (x−a)/r and evaluate the boundary data at a + ry. The formula
  gives the interior values and the continuous extension agrees with
  the given data on the entire boundary.
- In Proposition 2.4.3(ii), `circleSubmean` uses any continuous boundary
  majorant b. Such a majorant exists by upper semicontinuity and
  compactness. Subtracting the integral of the nonnegative deficit b − f
  from the integral of b gives the extended Lebesgue integral of f.
  The inequality tests every real lower bound t for the integral of
  b − f, subtracting t/(2π) from the average of b. If that integral is
  finite, taking t equal to its value gives the ordinary inequality.
  If it is infinite, the tests force the center value to be minus infinity.
- Exercise 2.4.26(a) compares the sets of all extended-real lower
  bounds of two means. The predicate `circleMeanAtLeast` generalizes
  `circleSubmean` by testing an arbitrary value in place of the center
  value. Inclusion of the sets of lower bounds is equivalent to the
  claimed inequality. The common normalizing factor 2π is positive.
- Exercise 2.4.16 indexes the sequence from zero and sums in `EReal`.
  The proof establishes `HasSum` over finite subsets before using
  `tsum`, so the value at a point of divergence to minus infinity is
  genuinely `⊥`. The local comparison argument uses the finite-sum
  bounds proved in the course of Exercise 2.4.24.
- Exercise 2.4.17(b) on p. 83 sets the first pole at 1, which violates
  the introductory requirement that every pole lie in the open unit disc.
  `reciprocalPole i` retains the printed sequence, starting at 1 when
  i = 0. Part (a) applies to bounded poles even when one lies on the
  boundary. Part (b) tests continuity within the open disc at zero,
  where the poles with positive index form an interior sequence.
- Exercise 2.4.19 uses `EuclideanSpace ℂ (Fin n)` with its real inner
  product to compute the ambient Laplacian. The real inner product
  with the kth coordinate vector is the real part of coordinate k.
  This identifies the quadratic counterexample with the example on p. 10.
- Exercise 2.4.20 represents ∂u on a vector v by
  `(Du(v) − i Du(iv))/2`. The real-linear map has complex-linear
  values in the direction variable by `holomorphicPart_rotate`.
  Taking v along each coordinate axis gives the coefficients of the
  one-form in Lebl's hint. On a ball about p its primitive F satisfies
  `2 Re F + u(p) = u`, including the case of nonzero center value.
- In Proposition 2.4.9 (p. 85), `complexHessianMatrix` evaluates the
  Hermitian form of §2.3 on the coordinate basis. Its quadratic form
  on `v` is `ComplexHessian u p v v`. The real part is one quarter
  of the Laplacian on the complex line with direction `v` at `p`.
  Taking the origin of that line at `p` implements the translation
  in Lebl's proof. The eigenvector basis gives the diagonal coordinates.
- In the smoothing argument on p. 86, `innerRegion U ε` consists of
  centers admitting a closed ball of radius strictly greater than ε
  inside U. This also handles the case of the whole space. The function
  `truncatedData` takes the maximum with −1/ε before conversion to a
  real value. Where the kernel is nonzero that maximum is finite.
  `mollified` uses the first translated integral in Lebl's proof.
- On p. 87 the second translated integral is `kernelMean` with
  the map sending `w` to `z - w`. The kernel vanishes off the closed
  ball of radius ε. Restricting to this ball keeps all the translated
  discs inside the original open set when applying Fubini.
- For the pointwise bound on p. 87, `EuclideanSpace ℂ (Fin n)`
  carries the Euclidean norm and volume of ℂⁿ. Lebl's successive
  angular integrals are implemented by rotating each coordinate
  through a full circle and applying Fubini. Starting the angle
  at the given coordinate's phase has no effect on the average.
  The radial variables stay in the volume measure throughout, so
  their polar Jacobian requires no separate change of variables.
  A zero coordinate gives a constant circle and needs no chosen phase.
- Exercise 2.4.28 uses the untruncated radial convolution of the
  pluriharmonic function, which is already bounded below on each
  compact support ball. The optional cutoff on p. 86 can change
  even a constant below −1/ε. A local shift places the data above
  the cutoff, then normalization removes the shift exactly.
- Exercise 2.4.29 refers back to a function with extended-real values.
  `exercise_2_4_29` uses the unique uniformity of the compact order
  topology of `EReal`. A bound from below is needed only at finite
  values. At minus infinity the moving cutoff also tends to minus
  infinity. For continuous real-valued functions,
  `realMollificationsConverge` gives the ordinary real uniform estimate.
- `CompactlyInside K U` requires the ambient closure of `K` to be
  compact and contained in `U`. `FunctionalHull` uses extended-real
  suprema for an explicit test family. `HolomorphicHull` uses **all**
  real upper bounds on each holomorphic modulus, so it does not rely on
  a finite real supremum for the empty set or an unbounded image.
- In `PlaneHullByComponents` the complement of a compact K is taken in
  the domain D. A component contributes to the hull exactly when its
  ambient closure is compact and stays in D. This excludes bounded
  components touching a puncture of D. Evaluation at the sole index
  identifies `Space 1` with the complex plane in the spectrum argument.
- `HartogsPseudoconvex` asks for a continuous real-valued plurisubharmonic
  exhaustion with relatively compact strict sublevels. This does not
  require smooth boundary or encode the Levi condition. The disc criterion
  compares the union of images of the rims with that of the closed discs.
  Chapter01's nonconstant discs are used; auxiliary deformations handle
  constant slices separately.
- On p. 96 the unit inward normal `n` is the imaginary axis of the last
  coordinate. Its real axis is `-I • n`. The graph is over the real
  orthogonal complement of `n`, with the point of tangency as origin.
  This keeps the unitary geometry without choosing a basis in the
  remaining complex directions. Translation by `t • n` subtracts `t`
  from the definer, so its differential and Hessian are unchanged.
- In (2.6) the row of holomorphic derivatives acts complex linearly
  on the test vector. For the inner product linear in its second
  argument, the vector representing this row has conjugate entries.
  The orthogonal projection is onto the line spanned by that vector.
  A bound for the real Hessian in operator norm controls both terms
  of the real part of the mixed block in (2.7).
- On a proper domain the boundary-distance test uses Euclidean coordinates
  via `euclid`, not product-norm balls. A directional radius is in `ℝ≥0∞`
  and controls an open parameter disc, not its rim. Its negative logarithm
  is `⊥` at infinite radius. Whole space is handled separately from the
  finite boundary-distance statements.
- Log coordinates of a complete Reinhardt domain use only points with
  no zero coordinate. Completeness still controls the axes. The weighted
  product uses nonnegative real exponents, including `0 ^ (0 : ℝ) = 1`;
  monomial approximations round exponents upward. Absolute convergence
  is distinguished from the interior of the convergence set.

## Chapter03

### Real forms, polarization and traces (§§3.1–3.2)

- `AnalyticOnNhd ℝ` uses a convergent multilinear expansion at every
  point. Its degree `m` term is evaluated on `m` copies of the displacement.
  A `Frame` expands each term into ordered words before extending the
  scalar coordinates complex-linearly. The two `RealForm` instances use
  the usual real inclusion and `z ↦ (z, bar z)`. A contractive projection
  keeps the center of an overlap test on the common real slice. Uniqueness
  is `EqOn` on the chosen domain, not equality of ambient functions outside
  it. The extension domain need not contain a uniform tube or a product.
- A pointwise differential relation tests the base point and the full jet
  of a smooth real function, including its value. It must work on every
  open set. This includes finite-order systems but not uniform derivative
  bounds across a neighborhood.
- `AnalyticGraphHypersurface` singles out a coordinate of `RealSpace (n+1)`.
  `AnalyticRegularLevel` instead uses a real defining equation of class
  `ω`, regular throughout its chart. A polarized graph has coordinates
  `((z, ζ), w)` and a separate dependent height `ω`; `ζ` is independent
  until restriction to the diagonal. Reflection conjugates inputs and
  output; the inverse law also swaps the blocks. All identities near the
  base point are germ statements, with centering made explicit.
- `PolarizedUnitaryNormalCoordinates` uses complex dimension n+1 with
  n horizontal coordinates. The unitary condition is the squared
  Euclidean norm identity in this splitting. Multiplying the polarized
  defining equation by 2i gives ω − w + 2i P(z, ζ, (w+ω)/2). Its height
  solution has derivative dw at zero, so both horizontal blocks vanish.
- `AntiholomorphicGraphFrame` uses coordinates in the conjugate
  variables. A real vector v in the complex tangent gives the pair
  (v, iv) in the complexification. Half of this pair acts on the
  conjugate coordinates by the componentwise conjugate of v. These
  are the coefficients used in the span of `graphField`.
- `RegularOnSubset` requires local ambient representatives, not just
  within-set differentiability. With `J v = I • v`, the pair `(v, J v)`
  represents an antiholomorphic tangent up to normalization. Its action
  is `D v + I * D (J v)`. Smoothness of a closed-domain trace is stronger
  than `DiffContOnCl ℂ`, which asks for interior holomorphy and continuity
  on the closure. Boundary patch equality is relative to the frontier.
  The Severi argument uses a holomorphic retraction of the polarized
  level along a transverse vertical line, not a presumed normal form.

- `ContinuousCR` uses the distributional convention in Remark 3.2.4.
  A chart has an open domain in ℝ^(2n−1) and a smooth inverse on the
  hypersurface. In the chart the real vector densities a and b satisfy
  Dφ(b) = i Dφ(a). Each test includes its volume density. Its transpose
  is −div(a + ib), paired bilinearly with the trace pulled back by φ.
  Transport multiplies the target density by the absolute Jacobian
  of the coordinate map. `CRTest.Density.overlap` proves equality of
  the two pairings on the common patch.

### Approximation and extension (§§3.3–3.4)

- `Space n` has the product norm; real Gaussian integration instead uses
  `Column n`, a Euclidean space with its volume measure. The complex square
  is bilinear, not the squared norm. A complex matrix acts on real columns
  by its two real blocks. Positivity of the real block is tested by its
  quadratic form without requiring symmetry. The determinant in the
  integrand is complex, with no absolute value. The scalar sector uses
  the Lebesgue integral, not a regularized oscillatory integral.
- In `SmoothCylinderCoordinates` the ambient dimension is `n+1`.
  `GraphParameters n` pairs the full real column with the first n
  imaginary coordinates. The graph height supplies the last imaginary
  part. The unitary map takes normalized coordinates back into the
  ambient space, and evaluation of a polynomial in a chosen original
  basis uses the inverse affine transformation.
- Alternating forms are evaluated as determinants. The slice amplitude
  includes the cutoff, trace and complex Jacobian. A positive index `j`
  rescales the real displacement by `√j`; the limit uses `atTop`, so
  the value at zero is immaterial. Moving both the base point and the
  displacement requires a strict derivative. The cylinder density takes
  the time column first, with transverse displacement `y` rather than its
  normalization. The uniform decay estimate includes `y = 0`.
  `StokesOnCutoffCylinder` evaluates the pulled-back exterior derivative
  on the time vector followed by the real coordinate vectors. The
  resulting boundary orientation is positive at time one and negative
  at zero, matching (3.1). The cutoff gives zero wall values.
  Polynomial approximation uses finite sums of complex monomials;
  adjoining conjugates is a different approximation problem.
- `PositiveLeviNormalSlice` keeps the eigenvalue indexing from
  Lemma 2.3.9. A positive index `i` plays the part of the first
  coordinate on p. 126. `lewySlice` adds the complex parameter to
  that coordinate, so centres with zero coordinate give the printed
  slices. The real Hessian test also covers nearby translated centres.
- A positive value of the Levi quadratic form on a complex tangent
  gives the negative side `r < 0`, with continuity on `r ≤ 0` in the
  chosen neighborhood. Negating the equation reverses the sides. When
  both signs occur the same approximating sequence can fill both sides.
  Theorem 3.4.1(i) chooses one open neighborhood before quantifying over
  the defining equation and trace. `DefinesOn` records the conditions
  of Definition 2.2.1 on this prescribed neighborhood. The quotient of
  two equations has locally constant sign by Exercise 2.2.2(a), so a
  connected ball suffices for the choice of orientation. The transfer
  arguments use the polynomials supplied by Theorem 3.3.1 on its fixed
  compact patch.
- `lewyCommonNeighborhood` keeps all three conclusions of Theorem 3.4.1
  on one neighborhood. Part (iii) uses the local translated-disc proof
  of Theorem 2.3.11 from p. 77. The open negative side of a patch may
  have corners at the edge, so smoothness of its entire boundary is
  unavailable. A strictly inward translation and Theorem 2.1.7 suffice
  near the point. Star-shapedness of the overlap in small balls fixes
  the branch of continuation by the identity theorem.
- In Corollary 3.4.2, `p058_l55 true U` includes boundedness, the
  domain condition, smooth boundary and the positive real tangent
  Hessian test. The proof transports this test to Euclidean coordinates
  by Exercise 2.2.8 to apply the normal-graph argument on p. 62.
  The resulting segment convexity holds in the original product norm
  on `Space n`. This lets Exercise 3.4.1 and the gluing step apply
  directly to the domains used for Lewy’s theorem.
- The Hartogs–Bochner assertion on p. 128 is a statement without
  proof. `HartogsBochnerExtension` takes the C¹ traces of Remark 3.2.4
  and `smoothTraceExtension` specializes to smooth traces. The domain
  has connected smooth boundary throughout. The supplied argument
  uses Theorem 4.2.1 from the next chapter, which is proved independently
  by the plane formula. Weak compatibility means equality after testing
  the two mixed derivatives against every compactly supported smooth
  scalar function. The compact support theorem is applied only after
  convolution has produced smooth coefficients. The extension is
  continuous on the closure and holomorphic in the domain.
- Sphere examples use the Euclidean norm. The Hopf test takes `k+1`
  for `k : ℕ`, never the constant coefficient. In Exercise 3.4.3 the
  coordinate map pulls back the Euclidean ball together with its CR
  data, preserving strong convexity by Exercise 2.2.8. Corollary 3.4.2
  gives the jointly holomorphic filling recovered by the radial Cauchy
  formula. For removability we use ambient complex
  differentiability at every point off the hypersurface. A transverse
  slice has a local slope bound, so horizontal bisection and Cauchy's
  theorem leave only thin rectangles with small oscillation. Two such
  directions suffice to recover a possibly tangent line by composition.

## Chapter04

### Plane integrals and compact support (§§4.1–4.3)

- `volume` on ℂ is positive real area. The ordered wedge `dz ∧ d z̄`
  is −2i times that area. Consequently `areaTerm U g z` integrates
  `g w / (w-z)` against area and multiplies by −1/π. A value assigned to
  the integrand at the pole does not remove the need for integrability.
  The centered circle average uses the angular interval [−π,π] and
  normalization 1/(2π). The centered formula uses globally C¹ data.
- For Theorem 4.1.1, `PositiveBoundary U Γ` represents the positive
  boundary by the finite cycle of closed piecewise C¹ paths described
  on p. 205. Its trace is the frontier, and its total winding number
  is one in U and zero outside the closure, including in holes.
  The argument only needs the total index, so it also allows subdivisions
  of the parametrization. Appendix B constructs this cycle from the
  local arcs and the exterior approach condition. Interior C¹
  regularity and bounds on the real differential at 1 and i encode
  the bounded continuous coordinate partials. Continuity on the
  closure supplies the trace.
- `potential L` integrates the translated density against a fixed inverse
  variable. Compact support supplies a local common bound for the
  parameter derivatives. Smooth means `ContDiff ℝ ∞`; the bounded-domain
  solver assumes a smooth representative on an open neighborhood of the
  closure. Differentiability over ℂ means joint holomorphy on open sets.
- `Solves` includes smoothness and all coefficient identities. The
  closed support of a form is the union of the `tsupport`s of its
  coefficients. A second coordinate is essential for transverse
  vanishing, not for existence of the plane integral. For compact-hole
  filling we subtract a single entire-space solution from two cutoff
  potentials. Their difference gives the original data; the exterior
  correction vanishes on unbounded components. Uniqueness is `EqOn`
  on the domain, not global equality of arbitrary representatives.

- In Exercise 4.3.4 the strong Levi domain condition includes
  boundedness, smoothness and strong pseudoconvexity. Connectedness of
  the frontier is separate. The collar is one-sided. A finite cover
  by balls with closures in the original patches suffices for agreement
  of the local functions near each boundary point. No convexity of
  their interior intersections is assumed.

- In Exercise 4.3.6, `MovingCut.point z t` places the two entries
  of z in the first two coordinates and t in the third. Relative
  compactness requires the closure of the omitted slice in ℂ² to be
  compact and contained in the corresponding slice of U. The norm on
  ℂ² in the moving slit is the sup norm. Both domains are connected.

### Forms and extension (§§4.4–4.5)

- `Block n` is a finite set of `Fin n` indices, read in increasing order.
  `Slot n p` fixes its cardinality. A `Column n` uses all barred blocks
  with off-degree coefficients required to vanish on the relevant open
  set. `Biform` indexes these columns by the unbarred slots. Barred
  differentials come **first**; converting from unbarred-first order
  multiplies a bidegree by (−1)^(pq). Each insertion counts the strictly
  smaller indices. `Leibniz` uses finite sums of constant covector words
  in the exterior algebra of pairs of real-coordinate coefficient lists
  over ℂ, without imposing sorted order on intermediate wedge products.
- `Dolbeault` is a product of quotient spaces. All representatives are
  ambient functions but equalities of coefficients and primitives are
  restricted to the open set. Changes outside it represent the same
  class. At barred degree zero only a zero restriction is exact.
  Vanishing is `Subsingleton`; a nonzero class disproves it. In
  degree one `firstExact` is the scalar system. At higher degrees
  local primitives stabilize after exact cutoff corrections; degree
  one instead uses finite Taylor sums and geometric error bounds.
- In Exercise 4.4.5, `Pullback.prepend` inserts one covector and
  `Pullback.blade` expands a product of coordinate differentials by
  successive insertions. This computes the corresponding minors with
  the insertion signs used in `db`. The rows depend on the base point.
  The quotient maps are inverse because their composites agree on the
  open sets, and a column restricting to zero is the boundary of zero.
  The isomorphism fixes the unbarred slot labels and transports each
  barred column. It asserts the complex vector space equivalence.
- Exercise 4.4.16 uses `EuclideanBall` at both radii. The auxiliary
  polydisc is in the coordinate sup norm. A smooth closed form of
  bidegree (p,q+1) is a family of closed columns indexed by `Slot n p`.
  The result packages the primitives in a `Biform` of bidegree (p,q).
- For Exercise 4.4.17, `PrimitiveExhaustion` records the nested open
  sets, solvability on the preceding set, and holomorphic approximation
  there. The Euclidean ball construction verifies all three conditions
  for any center and positive radius. The result includes the unit ball.
- Exercise 4.4.18 uses the translated `Laurent.region` of Exercise 1.2.4.
  Any finite set of factors may be punctured, including the empty set.
  Each factor before puncturing is a disc of positive radius or ℂ.
  The extra coordinate records the reciprocal of a product. We change
  coordinates only where the denominator is nonzero. The graph itself
  is the zero locus of the entire function (t,z) ↦ t f(z) − 1.
- In Exercise 4.4.19 the column complex uses `Space 1`. Evaluation
  at the unique coordinate and the constant one-coordinate vector
  identify this space with ℂ for the area integral and Runge's theorem.
  The exhaustion stages need only be open and bounded. Their closures
  lie in the next stage, even when the stages are disconnected.
- In the counterexample to Exercise 4.4.21 the coordinates z, w, t
  have indices 0, 1, 2. The radius vector has three entries equal to
  one. The first group is nonzero on the intersection with this box
  and vanishes on the full domain. The two conclusions concern the
  same barred degree and use the same column complex. The regular
  Laurent part is the inner Cauchy integral from Exercise 1.2.4.
- For the local step of Exercise 4.4.22, `LeviSlice.Signature` uses
  a complex tangent frame and the associated Hermitian matrix as in
  Lemma 2.3.9. In ambient dimension n+2 a single distinguished index
  has a negative eigenvalue and the remaining n indices have positive
  eigenvalues. The oriented defining function includes boundary
  membership. The polyradii vary independently below a common bound.
- The extension claim on p. 146 uses `Cartan.Full U K` for a compact
  subset K of U equal to its holomorphic hull in U. Only the finite
  graph in the ambient polydisc is required to be saturated for entire
  functions. Its defining equations need only be holomorphic over U.
  The score uses the supremum norm of the graph defect and the sum of
  squared coordinate moduli for the ambient weight. The local maximum
  principle uses a strict minimum of the real part after subtracting
  a holomorphic peak function from one.
- An `AffineChart k n` has a split injection and a chosen left inverse.
  Its intrinsic dimension is k, not n−k. The adapted face has coordinate
  zero fixed to a complex constant; `Fin.succEmb` inserts the remaining
  indices without changing their order. `embedTail` iterates this
  construction. For Theorem 4.5.3, `adaptedFrame` extends the given flat's
  axes to an ambient complex frame. The full `Adapted.transform` uses
  the constant linear minors in the unbarred slots and the conjugate
  Jacobian in each barred column. `affineTrace` performs this change
  before discarding both normal differentials. The coordinate results
  refer to the fixed face directly. The proof of Theorem 4.5.6 needs
  only coordinate faces: lift a Bézout identity on one slice, then
  divide its vanishing discrepancy by the remaining linear coordinate.

### Cousin data (§4.6)

- `Cover` allows arbitrary index types, empty overlaps and repeated
  indices. Additive transitions use `f i - f j`; multiplicative ones use
  `f i / f j` with nowhere-zero factors. Meromorphic representatives keep
  their dense regular loci and local fraction equations from Chapter01.
  Smooth partitions use a closed graph over the open set so the support
  conditions are relative to the domain, not to its closure.
- `ReducedEquation` tests the differential on the zero locus. Ratios are
  expressed by product identities across zeros, not by evaluating division
  at zero. A refinement by balls has convex overlaps. Choose a branch
  for one orientation of each pair and negate it for the reverse pair.
  The logarithmic defect on triple overlaps is an integral multiple of 2πi. A
  continuous splitting yields local logarithms whose differences have
  holomorphic exponentials. For prescribed orders, each zero carries a
  positive integer power and a local nonvanishing factor; no enumeration
  of the discrete set or convergence of an infinite product is assumed.
- For Exercise 4.6.5, a continuous unit v with r = gv on a neighborhood
  of each point of M expresses the extension of r/g there. This identity
  implies that g is nonzero off M in that neighborhood. The counterexample
  quantifies over every local reduced r and exhibits a further zero of g
  in U outside M. Its winding argument compares the changes of a continuous
  logarithm on the two-parameter family of loops.
- The footnote on p. 155 allows singular hypersurfaces. In
  `SingularDivisor.Generates` the equation divides every holomorphic
  germ vanishing on the set, at each point of its patch. The original
  equations may have repeated factors. The conclusion about nonzero
  differentials applies at points admitting a regular local equation.
  The cover used to solve Cousin II has one patch per point of U.
- The second footnote on p. 155 uses normalized cubical singular
  cohomology. `Cubical.IntegralH2Vanishes X` expresses exactness at
  degree two over ℤ. A cochain assigns an integer to each continuous
  map from the closed unit cube of its degree into X and vanishes on
  maps ignoring any coordinate. These are precisely homomorphisms on
  the free cubical chains modulo degenerate cubes. The coboundary sums
  opposite-face differences with signs +, −, + in coordinate order.
  `delta_normal`, `delta_two_normal` and `coboundary_squared` check
  normalization and the complex identity. The comparison constructs
  a cocycle on all singular squares, including squares whose image
  lies in no single patch. No comparison theorem is assumed.
- For the parenthesis on p. 156, `PlaneUnits.Splits K L S f` expresses
  equality on S with a quotient of continuous units on K and L.
  The applications take S to be a compact intersection or a stage
  of an exhaustion. A stage consists of the points of norm at most
  k + 1 at distance at least 1/(k + 1) from every exterior point.
  This convention also covers the whole plane. The coordinate
  identification of ℂ with `Space 1` retains the original arbitrary
  cover throughout. The conclusion `p154_l32` gives holomorphic units.

## Chapter05

### Martinelli coefficients and integration (§5.1)

- `E n` is complex Euclidean space with real dimension `2*n`. Slot `i` of
  `BochnerMartinelli` deletes just the barred letter at index `i` from the
  alternating barred/unbarred word. In real order `x₁,y₁,…,xₙ,yₙ` each
  barred-first block contributes `2i`. Reinsertion crosses `2*i.val`
  letters, so `(n−1)!/(2πi)ⁿ` becomes `(n−1)!/πⁿ` in the volume integral.
  Values assigned at the pole by field division have no integral effect.
- `boundaryAction` is a current: integrate the derivative of a regular
  extension after subtracting a compactly supported copy near the pole.
  It is not defined as a surface integral. `boundaryFlux` instead uses
  `FluxData.area` and the outward complex normal with the factor `1/2`.
  Their identification uses `FluxData.gauss`, a hypothesis about
  nonsingular fields. The compact formula, radial-cutoff mean and
  compact solution use no such data.
- `theorem_5_1_1` uses `Chapter02.SmoothBoundary`, the oriented
  defining functions of §2.2. As in the current version, smoothness
  of f on the closure is represented by an extension to a neighborhood
  V. One continuous derivative on V suffices. `Graph.Atlas U V` is
  constructed from these hypotheses. The theorem gives the same
  result for every choice of such charts and weights.
- In a volume-preserving frame write the interior as t < φ(y).
  Integrating the contraction of the volume form with v over this
  graph uses the coefficient vₜ − Dφ(y)vᵧ against ordinary dy.
  Indeed, subtracting the tangent vector (vᵧ, Dφ(y)vᵧ) leaves this
  multiple of the positive vertical vector. Taking the outward
  direction first fixes the sign, independently of the frame’s
  orientation. This coefficient already includes the area factor.
  For the omitted barred differential, `Graph.barredIntegral` combines
  the two coordinate contractions with coefficients 1/2 and i/2.
  The interleaved volume multiplier (2i)ⁿ gives `scale n` as above.
  `martinelliIntegral` thus uses direct graph integrals on the frontier.
- `sphereTransform` uses polar surface area and the unit sphere's
  outward normal `x`. For the trace `conj (x i)`, its barred derivative
  at zero in slot `i` is `scale n * (n−1)/2` times the surface integral
  of `‖x i‖²`. This shows noncancellation after integration when `n ≥ 2`.

### Bergman and Hardy kernels (§§5.2–5.3)

- `Space n` uses product coordinates and `bulk U` is ordinary product
  volume restricted to `U`. `euclid` changes the norm, not the volume;
  `euclid_volume` compares Gaussians to fix the Haar scalar. The Bergman
  subspace lives in `Lp ℂ 2`; evaluations use the unique holomorphic
  representative on an open set, not an arbitrary a.e. representative.
- In the example on p. 161, `ThinBoxes.region` is the union of the
  images of polydiscs under complex shears with determinant one.
  Before doubling, the first two radii are 4ᵏ and 2⁻ʲ⁻ᵏ/4ᵏ, and the
  others are one. The index j selects a line through the origin from
  a countable family with dense slopes. The index k exhausts that line
  while allowing a summable bound for volume. The conclusion asserts
  both module finiteness and complex dimension one.
- On p. 161, `PlanarBergmanDichotomy` uses `Space 1` for the plane.
  The unique coordinate preserves volume. `Subsingleton (A U)` expresses
  triviality and `¬ Module.Finite ℂ (A U)` expresses infinite dimension.
  Divided differences take the derivative at their centers. In the
  null-complement case the auxiliary independent family lives in
  `A U × ℂ`, which would be finite dimensional if `A U` were.
- In Exercise 5.2.3(b), `regularSet U g` is the complement in `U` of
  the zero set of the nontrivial holomorphic function `g`. The extension
  agrees pointwise there and preserves the Bergman norm. Transverse
  discs use the full center variable and complex parameter `t`. For
  each fixed `t`, translation by `t • v` preserves ambient volume.
- Mathlib's inner product is linear in its second argument. Book
  `⟨f,g⟩` is `⟪g,f⟫_ℂ`. Kernel functions take the original points `z,w`
  and represent the book value at `z,conj w`. The jointly holomorphic
  version uses an explicit reflection on the second domain. The basis
  sum is a net of finite sums; uniform convergence uses Dini on diagonal
  tails, not just a bound on the complete absolute sum.
- On p. 165, `smoothSurfaceMeasure` pulls normalized Hausdorff measure
  back to `Surface U` under its inclusion in Euclidean coordinates.
  The dimension is 2n − 1, and `BoundaryArea.flat_area` fixes the
  normalization on isometric copies of the model hyperplane. Local
  graphs prove finiteness and full support independently of any chart
  choice. The ball calculation below uses its own polar construction.
- `Surface U` is the frontier subtype. `Hardy` closes the submodule of
  genuine continuous traces in boundary L². The input `P z` represents
  the conjugate of a Poisson density. `DirichletData` records its
  continuity and harmonic reproduction separately from the abstract
  Riesz calculation. Boundary values are a.e.; the two boundary faces
  do not prescribe a value when both arguments are on the boundary.
- For smooth bounded domains of positive complex dimension, `p165_l35`
  supplies the full `DirichletData` used on p. 165. For each interior
  point its representing vector belongs to the L² closure of the traces
  of harmonic functions continuous on the closure. Projection makes
  this choice independent of the functional extension. The kernel
  density in the integral is the conjugate of the vector. Continuity is
  in the L² norm. The result concerns reproduction on this test class
  and makes no claim of a pointwise boundary formula or of solvability
  for arbitrary prescribed continuous boundary values.
- Equation (5.2) takes its second argument η in the conjugate domain
  U*. The map `originalPoint` conjugates η coordinate by coordinate to
  recover w in U. The second factor is then the complex conjugate of
  the basis function evaluated at w. The partial sums run over finite
  subsets of the basis index set. The Hardy evaluations and interior
  kernel agree for any choice satisfying `DirichletData`.
- For the ball, `surfaceArea` is transported from `volume.toSphere`, not
  normalized to probability. The squared bulk and boundary monomial norms
  are `πⁿα!/(n+|α|)!` and `2πⁿα!/(n−1+|α|)!`. The pairing in the closed
  formulas is `∑ zᵢ conj(wᵢ)`. The Bergman denominator has exponent `n+1`
  with factor `n!/πⁿ`; the Szegő denominator has exponent `n` with
  factor `(n−1)!/(2πⁿ)`. At `n=1` the boundary measure is arc length.

## Chapter 6

- Function germs use `Filter.Germ (𝓝 p)`; set germs are germs of predicates.
  Containment means implication on one neighborhood, not containment of
  arbitrary representatives. `O p` restricts to germs holomorphic near the
  center. `VanishingIdeal p X` is an ideal there, whereas the local ring of
  functions on `X` is the quotient. `Presentation` fixes finitely many
  representatives for a generating family; the common zero set is invariant
  only as a germ. The initial family in `EquationsAt` need not be finite.
- In `Space n × ℂ` the last factor is the distinguished coordinate. A
  Weierstrass polynomial has holomorphic coefficients, fixed monic degree
  `k` and central specialization `X^k`. The division remainder has polynomial
  degree strictly below `k`, including the zero polynomial for `k = 0`.
  A finite vertical order is a hypothesis on the line restriction, not an
  assertion about the order of the full Taylor expansion.
- On pp. 170–171, `fiber f x` is the vertical restriction at x and
  `moment f r 0` its normalized logarithmic derivative integral.
  `CountIn` counts the zeros on the open disc by analytic order.
  The surrounding product neighborhood gives joint analyticity at
  every point over the closed vertical disc. `p170_l34` allows any
  connected base and any initial fiber with the prescribed count.
- For the weighted argument principle on pp. 171–172,
  `p171_l52_inner` uses radii tending to r from below. The exact
  value is attained eventually. `p171_l52_counterexample` proves
  nonintegrability independently of Lean's default value for an
  undefined integral. `p171_l52_powers` uses the original radius
  when the fiber is holomorphic on a neighborhood of the closed disc.
- On p. 172, `ListsZeros` assigns an index to each copy of a zero.
  The equality for arbitrary weights counts its analytic multiplicity.
  These lists need no regularity in the parameter. `p172_l17` constructs
  them from the initial count and proves holomorphy of the power sums
  and the coefficients of `rootProduct`.
- Exercise 6.2.2 (p. 173) uses `SymmetricInduction.drop` to set
  coordinate zero to zero. Symmetry allows this coordinate in place
  of the last one. `build m` substitutes elementary functions of
  degrees 1 through k in m variables into a k-variable polynomial.
  The induction controls total degree after every such substitution.
- Exercise 6.2.3 (p. 174) uses `elementary` for the k coordinates
  of degrees 1 through k. The inverse construction `smallRoots`
  supplies a representative for each tuple separately. The uniform
  bound uses only its radius and is independent of the root order.
- For the global ordering after Proposition 6.3.2 (p. 177),
  `RootSheets.Graph` records a zero together with its base point.
  Covering charts are required only over the open base. The lifts
  extend by zero off the base for the `DifferentiableOn` statement.
- The two contours on p. 178 use Appendix B's `Cycle` and
  `CycleIndex`. For λ the proof uses the sum of the outer circles
  in place of the single enclosing curve in Figure 6.4. Only its
  index at the zeros, avoidance of zeros and zero index off the
  domain enter the argument principle. The inner radii are half
  the outer radii, and all the closed outer discs lie in D.
- Exercise 6.3.4 (p. 180) uses continuous maps on the closed unit
  interval. `RootPath.interpolate` follows a finite subdivision and
  `RootPath.liftRegular` lifts over the nonzero discriminant locus.
  A filter refining the tails of the sequence of perturbations
  realizes pointwise convergence at every time simultaneously.
  `RootPath.limitContinuous` proves continuity separately.
- Exercise 6.4.7 (p. 182) uses `evaluate` from the Noetherian
  argument. The coefficients of `DistinguishedGerm` are germs.
  `Preparation.realize` chooses finitely many representatives on
  a common neighborhood. `Preparation.reflect` transfers divisibility
  by a distinguished polynomial back through evaluation.
- Theorem 6.4.2 (p. 182) uses `Multiset.Rel Associated` for
  agreement of the two products up to units and permutation.
  `Factoriality.compare` records a monic polynomial for each factor
  and its association with that factor in the original coordinates.
  `Factoriality.unique` compares the two products after making the
  same coordinate change on both sides.
- For the discriminant comparison on p. 180, irreducibility is
  taken over the base germ ring, as in Exercise 6.4.7. The coefficient
  vector lists the terms below the leading monomial. The map
  `GenericRoots.family` specializes a polynomial of germs to a germ
  of polynomials. It commutes with vertical differentiation and
  transfers the cleared Bézout identity to a common neighborhood.
- For Exercise 6.6.1 (p. 189) a complex linear coordinate
  identification expresses the product cylinder inside the space
  used by `Reg`. It suffices to assume that simple fibers accumulate
  at zero. This follows immediately from the printed open dense set.
  Either factor of degree zero is identically one on the entire base.
- The component correspondence on p. 194 uses `p194_l17` for a
  maximal irreducible subgerm. The defining germ may have repeated
  factors. Equality of sets in a neighborhood is expressed by
  `EventuallyEq` and association records multiplication by a unit.
- On p. 191, `VerticalFaces.onFace` uses equality in one radius
  and strict inequality in the other, as in the printed product.
  `fourLines` is in the original frame and L sends it to the new
  frame. The corrected statement treats each vertical coordinate
  as the last factor of its own product.
- Example 6.8.2 (p. 197) uses the difference of squared moduli
  minus the imaginary part of the last coordinate as definer.
  The Chapter 2 Hermitian form conjugates its first argument.
  The formula for the form holds on the whole ambient space.
  Nondegeneracy is asserted only on the complex tangent space.
- Exercise 6.8.1 (p. 198) uses `GraphAt` and local containment
  for the submanifold germ. The integral inequality twice the
  dimension greater than n minus one avoids rounding. Conjugating
  the graph parameters turns the first argument of the Levi form
  into a linear map to the dual of the complex tangent. The
  Chapter 2 zero index counts radical dimensions.
- Exercise 6.8.2 (p. 198) chooses the defining function with the
  sign of the pseudoconvex side. Only its nonnegative Levi test at
  the given point is needed. The conclusion is an inequality for
  the zero index of the restricted Hermitian form.
- The chart in Exercise 6.5.8 (p. 186) uses mutually inverse
  holomorphic germs between the original space and the product
  of the free and dependent coordinate spaces. The point goes
  to zero. The local graph equivalence holds for any subset,
  since the two implications only use the chart data.
- For Theorem 6.5.11 (p. 187), each chart of the singular locus
  has strictly smaller dimension than some regular charts of the
  original variety arbitrarily near its center. This compares all
  entries in the maximum on p. 186 and gives strict inequality
  whenever the two maxima exist. The chart bound is vacuous for
  an empty singular locus and assigns no dimension to the empty set.
  No analyticity assumption on the singular locus enters the proof.
- In the projection step for Theorem 6.5.11 the center is the
  origin. The critical locus in the source cylinder consists of the
  points of X where no neighborhood gives an injective restriction
  of the projection. Each completion is holomorphic throughout the
  cylinder and agrees with the base projection followed by inclusion
  at height zero on X. Its Jacobian is taken in the ambient space.
  The proof uses the single component of the local parametrization
  in §6.7 and the open projection lemma from Exercise 6.7.7.
- The irreducible case of Theorem 6.5.11 requires irreducibility
  only at the specified point of X. Translation and the flat chart
  criterion transport regularity. The proof chooses the finitely
  many projections before testing any nearby point. It includes
  dimension zero, where there is one choice of free coordinates
  and the single tilt suffices.
- The general Theorem 6.5.11 uses an irredundant finite family of
  analytic germs at each center. The singular loci of the members
  and the intersections of distinct members describe the singular
  locus on a common neighborhood. For every nonempty locus its
  global dimension is an attained maximum. In particular, if the
  singular locus is nonempty the theorem supplies both maxima and
  proves the printed strict inequality.
- In Exercise 6.6.4 (p. 190) the dense open part is written as
  the intersection of the patch with an ambient open set. Equality
  of the two germs means agreement in a neighborhood of the point.
  The discriminant theorem is applied to one local equation of
  the analytic set. Its zero set contains the patch and admits no
  other sheet nearby in the selected tube.
- Exercise 6.8.5 (p. 200) uses the real-analytic definer oriented
  toward the strongly pseudoconvex side and a polarization on the
  local product domain. Equality of germs is eventual equality
  of sets at the base point. Hermitian symmetry gives equal real
  parts for the two pure slices. The Hessian calculation keeps
  their two arguments separate until it takes the real part.
- Exercise 6.8.6 (p. 200) allows a different defining equation
  and polarization near each point. The parameter may range over
  any connected open subset of the complex plane, including the
  unit disc. Constancy is expressed as equality at every pair of
  parameter values.
- Example 6.8.7 (p. 202) uses a nontrivial complex inner product
  space for the horizontal coordinates. Taking its dimension to
  be n minus one gives the printed model and the Euclidean ball
  in the coordinate plane. Distances in a fixed horizontal plane
  equal those of the horizontal space. Only the values of the
  smooth function on nonnegative inputs enter the graph.
- Example 6.8.1 (p. 197) records the mutually inverse coordinate
  germs, the unit complex number for the final rotation and the
  smooth quotient separately. The quotient vanishes at the origin
  by the zero first derivative of the graph. The Levi conclusion
  includes every mixed pairing on the complex tangent space.
- Example 6.6.2 (p. 189) orders the six entries by rows and uses
  matrix rank over the complex numbers. The minor equations follow
  from rank and conversely give a factorization as an outer product.
  Row and column permutations carry the pivot chart to each of
  the six possible positions. The final claim concerns equality
  of the common zero germs of the functions. In the supplied proof
  the cyclic minors have column pairs (1,2), (2,3), (3,1), changing
  the sign of the printed (1,3) minor. Integer polynomials encode
  differential operators acting on complex holomorphic germs.
  Their pairing with a germ takes values in the complex numbers,
  so the positive integer factors from differentiation stay nonzero.
- For the component step on p. 188, `SheetSelection` stores the
  vertical entry first and projects to the tail. The ambient set
  may contain the entire product. The discriminant data are the
  output of §6.3. A point of the component witnesses nonemptiness.
  Local orderings need only agree as sets on overlaps.
- The product on p. 188 uses the local orderings of `p188_l23`.
  Its hypotheses apply to any selection with those orderings.
  Simplicity means that the polynomial root multiset has no
  repetitions. The closure equality is restricted to the open
  cylinder. The argument principle on p. 170 applies in coefficient
  space to the monic polynomial with the proposed height shifted
  to zero. Continuity of the extended coefficients then gives
  persistence over the original base.
- On pp. 188–189, the finite component product indexes the actual
  connected components without repetition. The upper bound counts
  distinct heights on one regular fiber. The closure argument and
  product equation apply in the given cylinder.
- Exercise 6.6.3 (p. 190) uses the original pure germ predicate.
  `AdaptedCylinder` transports graph dimensions by flat charts and
  restricts to the prepared cylinder. `ReducedProduct` proves the
  simple-root assertion and vanishing of the division remainder.
  The quotient defines a holomorphic germ even at a singular point.
- For the higher-codimension preparation on p. 189, `CylinderData`
  records a single linear frame followed by translation to the point
  of the germ. The two balls use the coordinate sup norms. Each
  vertical coordinate satisfies a separate polynomial equation.
  A tuple of roots need not lie in the variety. Finiteness and
  surjectivity refer to the actual fibers. This construction fits
  inside any prescribed neighborhood of a point in the pure germ.
- In `VectorSheets.Frame`, the projection uses the first block of the
  inverse affine coordinates. The sets `over` and `piece` live in the
  original ambient space. The former restricts the actual variety to
  the specified base set. The latter takes the closure of a component
  relative to the full open cylinder. The graph dimension and regular
  locus are defined for arbitrary sets, independently of analyticity.
- In the higher-codimension decomposition on p. 189, the equations
  for a component closure are indexed by all entire scalar functions.
  Definition 6.5.1 allows such a family. On regular fibers each
  product ranges over the actual points of the component, without a
  global ordering. The separating test function can depend on the
  point and on a convergent subsequence of ordered fibers.
- Corollary 6.6.3 uses a finite family in one open neighborhood
  of the base point. Each member is a pure hypersurface with
  connected regular locus. The empty germ uses an empty family.
- Exercise 6.6.2 uses one dense open base set for all factors and
  records both the root count and the absence of repetitions. Each
  factor has positive degree and exponent. The empty product covers
  a unit of order zero. The connected regular loci are taken in
  the original prepared cylinder.
- Exercise 6.6.6 takes closure inside the specified open ambient
  set. A union of regular components selects only finitely many
  factors in any adapted cylinder, with an empty product when
  the union misses that cylinder.
- Exercise 6.7.3 gives the no-separation formulation for all
  hypersurfaces and the `IsConnected` formulation for nonempty
  hypersurfaces. The empty set admits no splitting and its regular
  locus is empty, so the distinction matters.
- On p. 194 the absence of a global splitting is equivalent to
  `IsPreconnected (Reg X)` for every analytic X, including the
  empty subvariety. For nonempty X the regular locus is nonempty
  and satisfies `IsConnected (Reg X)` exactly when X is irreducible.
  Local dimensions may vary.
  In `pureEnvelopeOfGerm` the independent choices of coordinate
  roots give containment. Equality on a selected piece is a later
  consequence of germ irreducibility and propagation. For each open
  side H of a relative separation, the global analytic set is
  `U ∩ closure (Reg X ∩ H)`. The two open sets need only be disjoint
  on the regular locus.
- Exercise 6.7.2 quantifies over every representative of the same
  germ and every neighborhood. For germs through the point the
  regular locus is connected and nonempty. For the empty germ the
  empty representative has no separation.
- For Theorem 6.7.4, the inverse linear frame `A.L.symm` puts the
  original representative into product coordinates. The base
  projection `A.π` takes the first k entries. The theorem records
  the projected neighborhood and projected analytic set separately.
  With `E` the zero set of the common discriminant, `A.Ordered H T m`
  enumerates every fiber on T by m distinct holomorphic maps.
  The same E works for density, connectedness and the covering.
  The nonempty definition of `ProperSubvariety` holds when k is
  positive. For k zero no pair of subsets of the base can satisfy
  that definition and the exceptional set is empty.
- Exercise 6.7.4 uses the base coordinates followed by the
  vertical variable in the product. The equivalence `split`
  stores the vertical variable in slot zero of the finite tuple.
  The theorem supplies local holomorphic orderings in addition
  to the topological covering map. The exceptional set is the
  zero set of a holomorphic function that is not identically zero.
- For the continuation on pp. 195–196, a point of the left
  half-plane is the logarithm of a punctured-disc coordinate
  together with its choice of argument. Consecutive sectors in
  Figure 6.9 correspond to a translation by a full imaginary
  period. The finite fiber may be labeled at any logarithm.
  Local holomorphic graphs, bounded height and uniqueness of the
  limiting height at zero are the geometric inputs.
- Exercise 6.7.5 uses the coefficient germs of the monic
  polynomial and the irreducible plane germ as in the exercise.
  The projection to the one-dimensional base is evaluation at
  its sole coordinate. The parameter domain is the disc where
  the modulus of the kth power is less than the base radius.
  The image equality includes all polynomial roots over this
  base disc. The linear case uses its unique graph directly.
- Exercise 6.7.6 starts with local dimension one and local
  equations. It neither assumes purity nor prescribes one equation
  for the variety. The indexing type is finite and nonempty.
  Repeated factors of the containing equation may repeat a
  parametrization. Only the zero set is prescribed. The principal
  complex power chooses one root and the translates run through
  every choice.
- Exercise 6.7.7 translates the center to zero to apply Theorem
  6.7.4. After translating back, the fixed representative Z has
  `U ∩ closure Z = Z`. For every target the curve Y is a strict
  subset of Z and a subvariety of that same U. Irreducibility is
  global. Both `GlobalDimension Y 1` and `PureDimension Y 1` hold.
  The case of coincident points allows any line through the origin.
- The proof supplied for Exercise 6.7.11 uses preparation,
  division and the determinant of the Sylvester matrix. It
  chooses the parameter neighborhood by intersecting a small
  disc with the preimage of the target ball. The image equals
  the zero locus inside that ball and has local dimension one
  at the specified value.
- The obstruction on p. 197 uses a pure surface of local dimension
  two at the vertex. The domain can be any open subset of ℂ². The
  proof only requires that the map have values in the cone and hit
  the vertex. It therefore excludes injective local parametrizations
  even without requiring surjectivity onto a neighborhood.
- Theorem 6.7.6 uses the last coordinate of a finite tuple for
  the distinguished scalar base. All preceding coordinates are
  vertical. Its local form takes dimension one at the origin.
  The printed global reading remains paired with a counterexample
  where the line and the isolated origin have different local
  dimensions. In higher codimension the proof supplies the missing
  reduction to the plane instead of assuming local parametrization.
- In the counterexample on p. 191, `VerticalFaces.pair` identifies
  the coordinate model of the local ring with the product plane.
  The linear frame and both positive radii vary freely. An open
  face requires strict inequality in the other coordinate, excluding
  the distinguished boundary.
- For Theorem 6.6.5 there are two shrinkings. Each preparation
  uses its own cylinder, repairing the simultaneous face claim
  on p. 191. The joint discriminant in the intercept and tilt
  then gives a common neighborhood for all sufficiently small
  tilts. The finite spanning family permits a final intersection
  across directions. A regular chart supplies a transverse
  direction, and division proves the corresponding root simple.
  Exercise 6.6.7(b) separates the other intersections. The empty
  singular locus is covered separately.
- For p. 192, `ProjectionFrame.IsProjectionTest` records the linear
  frame, tilt, Weierstrass polynomial and joint discriminant.
  Both radii are restricted so the polynomial represents the given
  hypersurface along the entire sampled fiber in the open disc.
  The finite tests cut out the singular set inside the hypersurface.
  A separate finite presentation generates its vanishing ideal.
- In the basis construction, `ProjectionAlong` records the direction
  L(−e,1) of a tilted fiber. `BasisProjections.Directional` expresses
  the same test on parallel lines. Its value is constant on each
  line in the common neighborhood, its germ is nonzero, and its zeros
  detect the precise drop in the number of distinct intersections
  in the chosen disc. The linear height takes value one on the
  chosen vector. It need not annihilate the other basis vectors.
- The correction on p. 192 uses `frameFor B i` to swap slot i and slot
  zero before splitting off the height. The lemmas `frameBase` and
  `frameHeight` identify every coordinate with one of the original
  dual coordinates of B. Each `CoordinateDisc` contains just the
  origin of the central fiber as a zero and has a zero-free vertical
  boundary. The common neighborhood lies inside every cylinder.
  The simultaneous zero set is intersected with X.
- In Example 6.6.4 the prepared cylinder contains every
  root of each fiber polynomial. The discriminant inverse
  image can be empty. Only the nonempty case is assigned a
  codimension, since global dimension requires a regular point.
- For Exercise 6.6.7(a), generic simplicity means that the
  roots are distinct on a dense family of base points. The
  change of coordinates is inverted only near the origin. A
  separate compactness argument on the closed remainder of
  the bounded disc handles points far from the origin.
- In part (b), the prepared cylinder contains all roots over
  the fixed base point. Orders under the affine change prove
  generic simplicity of the new prepared factors. The bound
  from the argument principle holds on the original domain,
  including when several of the other roots are multiple.
- For Exercise 6.8.3 the derivative in the real w direction
  is one. The two complex lines are incomparable as germs.
  Projection along the x axis is finite on any contained
  germ through zero. Lifting plane branches converts the
  maximum modulus argument on discs into germ containment.
- A linear isomorphism from the product of the base and fiber
  coordinate spaces specifies the change of variables on p. 194.
  At each projection a graph on the base lifts over a smaller
  open set where the chosen root is separated from every other
  root. The resulting graph upstairs proves the dimension bound.
  The final line case identifies vertical isolation with finite
  analytic order by the identity theorem in one variable.
- For Theorem 6.7.4(iii), take a closed vertical ball inside
  one patch of defining equations. Its sphere misses the set
  over the origin by vertical isolation. Relative closedness
  and compactness of the sphere preserve this exclusion over
  a small base ball. This treats every fiber, including the
  fibers above the exceptional set.
- For the curve statement on p. 195, retain injectivity of
  each plane branch from Exercise 6.7.5. Lift a normalized
  lower curve by a branch over its parameter. Projection of
  the graph gives an analytic image germ. All sufficiently
  small base points lift through this image via power roots,
  so prime contraction forces the full curve germ to lie in
  the image. Compactness on a smaller closed disc proves
  continuity of the inverse on its open interior.
- The same representative must contain each disc in Exercise
  6.7.8. The smooth graph y = 1/(x(x−1)) with a free variable
  is locally irreducible. Analytic continuation forces every
  disc in any representative through the marked point to obey
  the polynomial equation on the entire unit disc. A uniform
  bound on the values of x at one half therefore bounds the
  entire projection if every point is reached. This handles
  the unrestricted existential quantifier on representatives.
- In Exercise 6.7.9 a link is an image of a nonconstant analytic
  disc containing both endpoints. Reflexive transitive closure
  allows a chain of length zero. To test local constancy of
  accessibility, label all roots of the prepared polynomial,
  repeating multiple roots. Mark the labels satisfying the
  remaining equations. The base sets with at least j marks are
  analytic by successive elimination. Along an arc in the base,
  Puiseux parametrizations control all limiting labels. A change
  from an entirely accessible fiber to one with an inaccessible
  point would give an extra mark at the limit. Descending on j
  and inducting on dimension proves local constancy on X.
- Exercise 6.7.10 uses the one-variable comparison on the
  open parameter disc. Only smaller closed discs are needed in
  harmonic comparison. No boundary extension of the link is assumed.
- On p. 201 density of regular points by itself does not allow
  replacing a singular center by a regular one. In the supplied
  justification a test patch in an irreducible germ detects
  containment in any subvariety of a prescribed ambient open
  set. Induct on dimension of the ambient space. Project along
  a direction of finite order, then lift a base test patch where
  the geometric root count is maximal. A sheet over an open
  subpatch satisfies all the equations. Containment on this
  sheet forces the projected intersection to cover the lower
  germ by analytic continuation. Local elimination over the
  compact fiber proves analyticity of that projection. The
  Weierstrass polynomial gives integrality, so equality of the
  contracted ideals and primality force germ containment.
  Apply the printed double Segre argument to each such patch.
- On p. 201 compactness of M alone does not imply compactness
  of the subset S. Take a furthest point a on the closure of
  the disc locus and use the shifted Euclidean norm ‖z + a‖,
  which peaks strictly at a there by the parallelogram law.
  Extend a nearby disc to the fixed patch by double polarity.
  Maximize on the closed set of nonisolated points of this
  extension intersected with the compact closure. The strict
  peak forces that maximum into the patch. At the maximizing
  point a nonconstant disc stays among nonisolated points by
  analytic continuation, contradicting the maximum principle.
- The structure sheaf is given directly by rings of sections,
  restrictions, identity and composition laws, and unique gluing
  on relative open covers. Its stalk uses the germ subring from
  Exercise 6.1.1. Restriction is onto by the local extension
  condition, and its kernel consists exactly of germs vanishing
  on the subvariety.
- An analytic set germ is a membership predicate germ admitting
  local holomorphic equations. The germ of the empty set maps to
  the unit ideal. The vanishing ideal is independent of the
  representative by `p183_l40`.
- For the general Nullstellensatz on p. 184, Lebl states the
  theorem without a full proof. The proof supplied here uses
  Weierstrass division on finitely many generators. Each scalar
  combination gives a resultant vanishing as a germ. Along a
  hypothetical sequence of bad fibers only countably many
  scalars are exceptional, so a single choice detects a common
  root on the sequence. This avoids intersecting infinitely many
  neighborhoods. Integrality modulo the prime finishes the induction.
- `FiberPolynomial` keeps the root multiset and identifies multiplicity
  with the analytic order at each zero. `zerosAt` and its `ncard` forget
  repetitions. The bounded-fiber condition excludes points of the **closure**
  of the zero set on the vertical frontier over the open base. The geometric
  discriminant uses ordered pairs of distinct labels, not a product over
  all positions in a multiset. At generic count zero the product is one.
  The corrected count is in `ℕ`, positive precisely for nonempty zero set.
- `Subvariety U X` requires local equations at **every** point of the open
  ambient `U`; `LocalVariety` asks only at points of `X`. Closedness in `U`
  does not assert closedness in the whole space. `GraphAt X p k` chooses
  `k` free coordinates and a holomorphic section, inverse to the projection
  locally on `X`. The singular locus is `X \ Reg X`. Local dimension takes
  the largest chart dimension accumulating at a member point, global
  dimension the largest attained chart dimension. Neither assigns a
  spurious dimension to the empty set. Purity asks for the same dimension
  at every regular point; purity of a germ uses a representative.
- Germ reducibility uses two incomparable analytic subgerms. Global
  reducibility requires a union of two incomparable subvarieties in the
  same ambient open set. A finite irredundant decomposition identifies
  components up to germ equality, not equality of representatives or an
  automatic correspondence with irreducible equation factors.
- The reflected domain is the preimage under coordinatewise conjugation.
  Polarization treats the two variable blocks as independent; the Segre
  fiber at `q` freezes the second at `bar q`. Restricting the fiber germ,
  changing the defining function on a connected regular complexification,
  and choosing a common smaller patch for regularity are distinct steps.

## Appendix A

- The default dimension of either real or complex coordinate space comes
  from `Chapter00.PositiveIndex` (`ℕ+`). Its values in the zero-based
  index type `ℕ` are exactly the numbers at least one. Explicit exceptions
  still use `Fin n` with unrestricted `n : ℕ`.
- The ambient type fixes a complement. The standard operators `closure`,
  `frontier` and `interior` likewise use its topology. In particular, for
  `f : U → ℂ` the nonzero locus and `tsupport f` are sets of the subtype
  `U`. Compact support means relative compactness of the former in `U`,
  not just compactness of its closure in a larger space.
- `f '' S` and `f ⁻¹' T` require no inverse. A point fiber is the preimage
  of a singleton. For a bijection, `Equiv.ofBijective` supplies the inverse
  point and the fiber is exactly its singleton. Restriction uses
  `S.restrict f`; pointwise agreement on the entire domain is equality
  of functions, not equality of their defining expressions.

## Appendix B

- A `RegularPath` has one continuous parametrization on a nondegenerate
  closed interval. Its finite subdivision `Pieces` carries a continuous
  nonzero velocity on each closed piece, agreeing with the derivative
  inside. The two velocity traces at a corner can differ. Integration
  uses `intervalIntegral`; changing values at the cuts has no effect.
  The trace is the entire image, whereas simplicity tests `(a,b]`.
- Jordan separation on p. 205 concerns these simple closed piecewise
  regular paths. Two points off the trace represent distinct components
  of its complement, one bounded and one unbounded. Every point off the
  trace has the same component as one of those representatives.
- `loop` and `Contour.ofCycle` realize a closed path and a finite sum of
  closed paths as integration functionals with compact trace. The
  fundamental theorem on the pieces gives vanishing on exact forms.
  Subtraction retains both traces. Indices are normalized by `2πi` and
  used off the trace; integrality for a loop is a theorem, not a field
  of the functional. `Inside` means off-trace with nonzero index.
  `Admissible` imposes indices zero or one and zero outside the open set.
- `ringPath` has positive radius and the usual counterclockwise
  `circleIntegral`. Cauchy on a disc uses `DiffContOnCl` and no extension
  past its circle. The index formulas instead require the entire trace
  inside the open holomorphy set.
  Triangle tests use the filled convex hull and correct the sign of the
  edge integral when the vertices were supplied in clockwise order.
- On p. 205, `PositiveBoundaryDecomposition` starts with a bounded
  open set and its `PiecewiseRegularBoundary`. It constructs finitely
  many disjoint simple closed paths covering the frontier and chooses
  their directions by the prescribed total winding. This existence
  statement needs no specified directions on the local charts. It
  leaves separate the comparison with a given parametrization having
  inward left normals at differentiability points.
- The approximation on pp. 205–206 uses the original positive
  boundary cycle of Theorem B.1. The smaller open sets are interiors
  of finite unions of closed grid squares. They exhaust compact
  subsets as the mesh tends to zero through positive values.
  Their polygonal boundary integrals sum the oriented sides after
  shared sides cancel. The exposed sides give exactly the frontier,
  including vertices where squares meet diagonally. No disjoint
  simple-loop decomposition is required of these approximants.
  For area integrals the half-open cells agree with the open set
  up to a null set. Green on one rectangle uses the same density
  2i times the barred derivative as Theorem B.2.
- Theorem B.2 uses the same `PositiveBoundary` cycle as Theorem 4.1.1.
  The integral of the form is the sum of the individual integrals
  `IntegrateComplexForm` along the paths. `Green.density` evaluates
  the form’s exterior derivative on the oriented basis 1 and i, so
  its integral uses ordinary area. No boundary derivative is required.
- Maps on open subsets are ambient functions with `DifferentiableOn`,
  `MapsTo`, `BijOn` and `EqOn` conditions. Inverse values use `invFunOn`.
  Simply connected domains use `IsSimplyConnected`.
  Monodromy specializes Chapter01 to one coordinate with
  the initial disc centered at the path start. Normal convergence means
  uniform convergence separately on every compact subset.
- On p. 207 `SimpleLoopCriterion` proves equivalence with testing
  the simple closed piecewise regular paths of pp. 204–205. The
  original parameter interval is traversed once by an increasing
  affine change from [0,1]. Simplicity is injectivity on (a,b].
  Path homotopies in the subtype of the domain keep the base point
  fixed. The conclusion covers every continuous loop.
- Taylor orders start at zero. Laurent powers use `ℤ`, with a summable
  majorant on each compact subset of the deleted disc. Residues use the
  normalized small-circle limit, identified with coefficient `-1` and
  with the integral on any index-one contour there. A pole has **nonempty**
  finite negative support. `PoleOrder` requires a positive clearing
  exponent and a nonzero analytic unit; the reciprocal has that same
  zero order. A sphere value uses `OnePoint ℂ`; the finite representative
  has no prescribed value at points assigned infinity.
- `Counts` records the exact finite set of enclosed zeros and poles
  with positive multiplicities, not a global finiteness condition.
  Weights multiply those multiplicities, with a minus sign for poles.
  A vanishing weight can remove the singularity. Circle moments and
  local stability use an open neighborhood of the closed disc so that
  `deriv` on the circle is the holomorphic derivative.
- Ordered products take the first `n` entries (`0` denotes the first),
  allowing a zero limit. Absolute convergence tests the corresponding
  product of `1 + ‖a k‖`. Primary factors use exponents `1,…,m`,
  with an empty sum at `m = 0`; prescribed principal parts start at
  inverse power one and have a nonzero coefficient at the specified order.
- For Runge’s theorem (B.30), `Runge.RationalWithPoles A` generates
  rational expressions by addition and multiplication from constants
  and 1/(b−z) for finite b in A. The coordinate z is a generator
  exactly when A contains infinity. Thus every finite denominator
  vanishes only at an allowed pole, and without infinity all generators
  have finite limits there. The totalized values at the poles play no
  role on K. Components are taken in the full spherical complement.
- For the supporting estimate in Theorem B.31, only the center a of
  the disc of radius r must lie outside K. The pole w may lie in K.
  The replacement F(z) + (w−m)F(z)² uses a common neighborhood and
  a common holomorphic F for every pole in the disc. It is bounded
  by 4000/r on K. We compare it with 1/(z−w) only at distances
  greater than 4r, with error at most 6000r²/|z−w|³. Thus there is
  no use of a totalized reciprocal at the pole.
- The smoothing estimate for Theorem B.31 uses the conjugate
  derivative on p. 7. For every sufficiently small positive r the
  same ε bounds the approximation error on K and r times the
  norm of that derivative on the whole plane. The smoothing uses
  a fixed normalized bump in coordinates rescaled by r/2. Neither
  a nonempty interior nor a connected complement is needed here.
- In Theorem B.31, `ContinuousOn f K` and complex differentiability
  on the interior constrain only the values of f on K. The integral
  step uses the sign 1/(z−w) with the positive factor 1/π, equivalent
  to the negative factor with 1/(w−z) on p. 133. Integrals use plane
  area measure. The conclusion supplies a Lean `Polynomial ℂ` and the
  strict pointwise bound for every z in K with one common tolerance.
- Theorem B.35 uses the open metric ball of radius |f′(0)|/4.
  The proof integrates the conjugate coordinate against dz, so
  its imaginary part is twice signed area. The circles are traversed
  in the increasing angular direction before applying 1/z + h(z).
  Zero is excluded from this auxiliary domain. The divided difference
  used to define g at the origin takes the actual derivative there.
- For Theorem B.36, the zero and pole sets index two products. A
  multiplicity function is required to be positive only on its own
  set. Each set misses a punctured neighborhood of every point of
  the domain. The quotient represents finite values off the pole
  set, where the zero condition is tested. At a pole the exact
  `PoleOrder` refers to the punctured germ.
- In Theorem B.37, `Factorization.listsZeros` says every term of the
  given sequence is a nonzero root and the count at each nonzero
  point stabilizes at its exact analytic order. The origin has a
  separate finite order, possibly zero. Escape from bounded sets is
  derived from isolated zeros. Both uniform limits use the ordered
  initial segments on each compact set, including sets meeting zeros.
- In Theorem B.38, prescribing P at a means f − P agrees on a
  punctured neighborhood of a with a function analytic at a. The
  theorem gives holomorphicity off the pole set and the exact order
  at each pole for every open U, including the empty set. For
  nonempty U it also gives `SphereMeromorphic`, whose definition
  requires a point of U where the function is finite.

## Appendix C

- `R k` is `Fin k → ℝ`, with the product topology and product Lebesgue
  measure, not a choice of inner product. A `Patch` carries an ambient
  open window, a relative source and continuous inverse, a parametrization
  smooth in ambient coordinates up to the face, and an injective differential.
  Full charts are the interior model; the last coordinate is nonnegative
  for upper charts. Curves also admit terminal charts on the other ray.
  `Boundary M k` uses failure of the source to be a neighborhood in the
  full coordinate space. It is **not** the ambient frontier.
- The local criterion for Figure C.1 concerns each point in a
  patch. At a full-dimensional interior point a smaller window
  can lie entirely in the manifold. Equality for the original,
  possibly larger window is a separate condition.
- On p. 217, `AbstractCharts.charts` is a local `ChartedSpace`
  structure on the subtype M. Its model has nonnegative last
  coordinate and is the whole parameter space in dimension zero.
  A continuous retraction clamps the last coordinate to zero when
  it is negative. Smoothness is checked on the chart overlap inside
  the half-space, where the retraction fixes every point.
- For the smooth-domain example on p. 217, `SmoothBoundary U` uses
  the signed local equations on p. 54. The corrected manifold is
  `closure U`. In each boundary chart the closure corresponds to
  the region where the defining function is nonpositive. Its wall
  maps to the frontier of U. The argument works for disconnected
  open sets as well.
- `Orientation` is a covering family with positive transition determinants,
  not necessarily maximal. For an inward last coordinate on an `m`-patch
  the outward-first convention gives the restricted coordinates sign
  `(-1)^m`. For curves the initial endpoint has weight `-1`, the final
  endpoint `+1`. For positive-dimensional boundaries,
  `InducedBoundaryOrientation` first constructs the atlas of raw
  restrictions, then applies the comparison sign to one coordinate
  to obtain an outward-first atlas. For curves,
  `ConsistentEndpointSigns` compares the incident rays locally.
- `Curve.follows` tests the chosen field against the two possible
  normalized velocities of each curve patch. The norm is the
  ambient coordinate norm. Only continuity on the embedded set is
  required. The patch restriction uses an open ambient window and
  the interior of its preimage in the full parameter line.
- A `Curve.Step` is a closed, nondegenerate interval in one
  parametrization. Its endpoints lie in the marked set and its
  open interval avoids the set. `Curve.joins` relates the two
  endpoint directions pointing into this interval. The uniqueness
  assertion allows a direction to have no partner.
- In `FiniteCurveDirections`, a pair consists of a marked point
  and a vector. Reversing a nonzero vector negates its Boolean
  choice. The choice is constant on successive forward directions.
  The finite set of marks need not cover the curve.
- `EveryCurveOrientable` uses the compact product of the discrete
  two-point choices at all pairs of points and tangent vectors.
  Agreement on a chart interval only tests two of these coordinates.
  Continuity is then proved locally by using a smaller parameter
  interval in the chart, intersected with the chart model.
- For the Möbius strip the text prescribes no ambient dimension.
  `Mobius.ribbon t h` uses two coordinates for the base circle at
  angle `2t` and two for the vector of signed length `h − 1` at
  angle `t`. The parameter rectangle is `[0,π] × [0,2]`. The exact
  relation on the two ends is `(0,h) ∼ (π,2 − h)`.
- `Mobius.core t` is the parameter pair `(πt,1)`. Its image makes
  one circuit for `0 ≤ t ≤ 1`. The determinant sign is the Jacobian
  divided by its absolute value. It is independent of any choice
  among the patches of the proposed orientation through that point.
- In the extension problem on p. 219, `AmbientExtension.extendsNear`
  asks for one extension that is smooth on a whole neighborhood and
  agrees with the given map on the relative neighborhood. At a
  boundary point this is required for both the parametrization
  and the function in that parametrization. The distinction matters
  because `SmoothFunction` uses `ContDiffOn` on the closed model side.
- In the supplied reflection construction, `Reflection.Index` pairs
  a moment order with a node of that block. The scales are at most
  −1. Their moments with the signed weights converge absolutely and
  equal 1 in every order, including order zero. For a multilinear
  derivative the reflection scales the normal component in each
  argument and leaves the tangential component unchanged. This
  identity concerns evaluation at a face fixed by the reflections.
- The two closed sides in `ReflectionSeries` are given by a real
  continuous linear functional `height`. An axis of height one
  determines the projection onto a transverse line. The proof works
  with any such axis. The local extension in `p219_l03_reflections`
  allows a finite-dimensional real normed source and a Banach target,
  so it applies to vector-valued charts and complex-valued functions.
  `SmoothAmbientExtension` applies it to both maps with height
  `x (Fin.last k)` on the upper model and `-x 0` on the terminal
  model. A full chart, including a zero-dimensional one, has open
  source and needs no reflection.
- Tangent arguments are real; the coefficient algebra is the exterior
  algebra of the dual of their complexification. `Smooth U k` uses finite
  sums of homogeneous constants multiplied by smooth scalar functions.
  `Index n k` is a size-`k` subset, read in increasing order. `D` takes
  real coordinate derivatives and multiplies by the corresponding generator
  on the **left**. `sections U k` selects representatives zero outside `U`;
  its differential takes derivatives only inside the open set. The quotient
  construction uses real linear maps; the singular comparison for real forms
  is distinct from cohomology with complex coefficients.
- `Intrinsic.forms M k q` assigns a smooth complex-valued alternating
  map of degree `q` to each parameter point of each chart of a
  `k`-dimensional manifold. All tangent arguments transform by the
  derivative of the transition. Values outside each source are fixed
  to zero. `Intrinsic.coordinateDifferential` proves Lebl's coordinate
  formula for every component, using the determinant pairing of
  p. 220 and relative derivatives on the face. Compatibility of the
  resulting forms is proved before defining the linear maps in the
  complex.
- `Intrinsic.realForms` is the fixed subspace of real-part projection.
  The lemma `real_iff` equates this condition with vanishing imaginary
  part on every tuple of real arguments. The real and complex groups
  are the quotients by `realExact` and `complexExact` using the
  coboundaries of p. 223. At degree zero `realInitial` checks that
  the denominator agrees with the image of the initial zero space.
- For `DegreeZero.singular` on p. 223, a singular zero-simplex is a
  point and a singular one-simplex is a continuous map of the unit
  interval. Real cochains in those degrees are arbitrary functions
  on these sets. The coboundary uses the terminal value minus the
  initial value. This computes the degree-zero quotient without
  imposing continuity on the cochains or smoothness on paths.
- For Theorem C.6, `FaceStokes.interiorDensity` evaluates the intrinsic
  differential on the parameter axes. `faceDensity` inserts the
  tangential axes via the last-coordinate plane. `faceDomain` is
  the edge of the source in these coordinates. When the chart meets
  the boundary, `restrictedSource` identifies this domain with the
  source of the boundary patch from p. 218. The sign is zero in
  full-space charts, (−1)ᵏ⁺¹ in upper charts of dimension k + 1,
  and positive at a terminal endpoint.
- `Intrinsic.WeightCover` uses smooth ambient weights subordinate to
  the windows of a chosen oriented atlas. The finite sum of the weights
  is one on the manifold. `WeightCover.part` multiplies an intrinsic
  form in each parametrization by the weight at the image point.
  `FaceStokes.interiorSum` integrates the derivatives of these pieces
  and `FaceStokes.faceSum` adds their signed face integrals.
- `Intrinsic.HasTopIntegral` uses any finite decomposition of a top
  form into smooth intrinsic forms supported compactly within oriented
  charts. Each summand integrates the coefficient on the ordered
  parameter axes. For a compact manifold, a common smooth partition
  compares these values across all decompositions and compatible
  oriented atlases. This construction only needs finite sums.
- `Restriction.restrict` sends a form to an embedded subset by
  composing a smaller chart with the inverse of a larger chart.
  The derivative of this change of parameters acts on each vector
  argument. Full rank of the larger chart identifies these vectors
  on overlaps. `Intrinsic.boundaryTrace` specializes this linear
  operation to the boundary, including degree zero.
- For a positive-dimensional boundary, `OutwardFirstBoundary` gives
  the sign comparing the restricted chart with any induced oriented
  boundary chart. `FaceStokes.signedChange` multiplies the transition
  determinant by this sign to recover the absolute Jacobian.
  `boundarySumIntegral` identifies the sum of the face contributions
  with the intrinsic oriented integral of the boundary restriction.
- `BoundaryOrientation` combines the two cases of Theorem C.6.
  In dimension zero it uses `InducedEndpointSigns` and the unordered
  signed sum of the evaluations of the restricted zero-form. In
  positive dimension it uses `OutwardFirstBoundary` and the intrinsic
  integral. `theorem_C_6` gives a common value and proves uniqueness
  for each integral separately.
- `ClassicalStokes.weightedIntegral` uses the partition of p. 221 with
  the classical vector calculus densities, including the tangent
  and area factors. The field has three scalar components smooth
  at each surface point. Complex coefficients allow real fields
  through the usual inclusion. The area vector follows the order
  of the two parameter axes.
- `OpenBand` has the same smooth lower and upper bounds as `Band`,
  with strict inequalities on the fibers of an open set. On fibers
  with integrable partial derivative, `OpenBand.extendSlice` extends
  the coefficient by integrating from the midpoint. Only almost
  everywhere values of the endpoint traces enter the formula.
- For a nonempty compact `Band`, `p224_l54_obstruction` uses the
  differentiability of the upper bound within the full projection
  at a horizontal extremum. The geometric obstruction concerns
  `Embedded` for the frontier and `EmbeddedWithBoundary` for the
  region in ambient dimension at least two. It does not invalidate
  the signed graph difference as a numerical functional.
- Chart integration uses **signed** row minors, never absolute values.
  `ParameterMeasureFactors` unfolds the default measure on `R k` in
  `ParametricIntegral` to the product over `Fin k`. The ambient
  dimension `n` indexes the rows available for the minors.
  `HasAtlasIntegral` requires integrable local densities and an unordered
  sum; subordination uses support closed relative to the manifold. Explicit
  circle and hemisphere formulas are parametrized integrals. The spherical
  columns are polar angle then azimuth, with polar angle integrated from
  zero to `π/2` and azimuth from `-π` to `π`.
- `SingleChartIndependence` compares two `HasSinglePatchIntegral`
  values in the same orientation. On the overlap the absolute value
  in the measure change applies to the positive transition determinant.
  The individual row minors retain their signs.
- `CompactAtlasIndependence` quantifies over all divisions of the
  given orientation, with arbitrary index types. A compact subset of
  the manifold contains the nonzero coefficients. This allows
  noncompact manifolds and infinite divisions. Only finitely many
  products of weights can meet the compact set.
- `PatchSumObstruction` tests only the convergence conditions in
  `HasAtlasIntegral`. The two families of indicator weights are
  locally constant on the open manifold. Each chart covers at most
  two intervals and no chart of this orientation contains the entire
  support. The example separates convergence of patch integrals
  from absolute integrability of the global density.
- For `j : Fin (n+1)` the increasing blade omitting `j` acquires the
  factor `(-1)^j.val` in its differential. `Band` describes **closed**
  coordinate fibers. `GraphFlux` takes upper minus lower with that factor.
  The compact-band formula assumes smooth extensions to a neighborhood;
  the local half-space result uses compactly supported smooth coefficients.
  Neither definition identifies a general manifold integral by fiat.

## Appendix D

- Closure is typed by binary operations on the carrier. D.1 and D.2
  include constructions from those operations as well as the laws of the
  bundled structures. D.2 uses `CommRing R` **and** `Nontrivial R`; the
  latter expresses `1 ≠ 0`. The domain and field predicates concern that
  fixed ring. A homomorphism of rings is unital. The nonunital convention
  is recorded separately, not used for ideals or polynomial extensions.
- Plane automorphisms form a subgroup of `Equiv.Perm U`. Total maps are
  representatives only; permutation equality ignores values off `U`.
  Membership agrees with Appendix B's inverse-on-the-set definition.
  The pointwise ring is Chapter01's subring on `U → ℂ`, with `U` open in
  `Fin n → ℂ`. Its unit criterion needs no connectedness or nonemptiness.
  Only the nontriviality condition fails on the empty set.
- `Ideal.span` is the intersection over containing ideals. Finite spans
  use `Fin k`, including `k = 0`. A PID requires `IsDomain` in addition
  to `IsPrincipalIdealRing`. Noetherianity quantifies over **all** ideals.
- In D.4, `f i` denotes the term numbered `i + 1`. `initial f k` uses
  precisely the first `k` terms. Zero pads a finished sequence; the
  nondecreasing degree assertion stops before padding. Degree minimization
  uses `natDegree` on nonzero choices. Cancellation uses `degree` and
  converts back only after excluding a zero difference. The shifted sum
  uses a degree **upper bound** and coefficient extraction, not additivity
  of degrees over rings with zero divisors.
- D.5 and D.6 pair `IsDomain` with `UniqueFactorizationMonoid`.
  `Multiset.Rel Associated` compares individual factors up to units,
  retains repetitions and forgets order. Nonzero nonunits have a nonempty
  product equal to the element itself. For the converse, a unit is
  associated to the empty product and zero is never factored.

## Appendix E

- In §E.1, simple functions have measurable fibers, finite range and a
  nonzero locus of **finite measure**, not necessarily finite cardinality.
  `FiniteSupportLowerIntegral` retains this restriction. On σ-finite
  spaces the draft identifies it with `lintegral` by truncating simple
  approximants on a finite-mass exhaustion. The infinite atom explains
  why this is not the definition used for general integration below.
- `approximationSupport` and `realApproximationSupport` use σ-finiteness
  of the measure restricted to the set where the limit is nonzero.
  This support is the ordinary function support. Pointwise convergence
  requires every such point to lie in at least one approximant's support.
  The constant one tests the universal statement `p230_l72_iff`.
- `ℝ≥0∞` allows infinite values and masses. `HasSignedIntegral` uses
  `EReal` and requires at least one finite sign mass. The Bochner integral
  represents finite integrals; Jensen does not presume integrability of
  the composition. The L² pairing conjugates the second factor, hence
  the reversed order of the Mathlib inner product. Counting integrals
  use unordered sums; `n + 1` preserves the first index in the example
  on `[0,1]`. Riemann integrability uses `BoxIntegral` on coordinate boxes.
- Almost-everywhere limits have measurable representatives. In E.1.4
  both differentiability and the uniform derivative bound hold off a
  common null set for all parameters. The derivative is measurable up
  to null sets by taking a limit of slopes.
- `p231_l68_general` gives existence on the product σ-algebra by charging
  measurable rectangles and taking the infimum over countable covers.
  It does not assert uniqueness. The section-based `Measure.prod` gives
  the rectangle formula for an s-finite second factor. The two-order
  formulas use s-finite factors, which include the σ-finite case.
  For integration on a measurable subset of `Fin n → ℝ`, `iterated`
  takes one real coordinate at a time after extending by zero.
  `Integrable` allows representatives changed on product-null sets;
  the witnesses for E.1.6 distinguish these from an everywhere measurable
  diagonal. The completed line uses `NullMeasurableSpace` and `completion`.
- `rectangleProductExists` exposes the countable-cover property in
  the construction of `p231_l68_general`. `RectangleProduct` records
  the rectangle masses and a countable cover by finite-price rectangles
  for each finite-mass set. A finite price allows a factor of infinite
  mass when the other factor is null. `RectangleProduct.Localization`
  retains these null strips separately from the two σ-finite restrictions.
  `integrableCompletion` checks equivalence of real integrability
  before and after completion.
- In §E.2 the real inner product places the normal first. A hyperplane
  needs a nonzero normal, whereas an affine function may be constant.
  The half-space intersection and singleton-contact formulations use
  positive ambient dimension. The extreme-point hull in E.2.5 has **no**
  closure. `intrinsicInterior` is relative to the affine span; an affine
  retraction reduces relative support to the ambient interior statement.
  The supremum of minorant values is attained at the contact point.
- In §E.3 `tsupport` closes the nonzero locus. `ContDiffOn` expresses
  smoothness on the open set in the relative Urysohn lemma; partition
  functions are smooth on the entire ambient space. A countable subcover
  of unit plateaus gives successive weights by multiplying each bump by
  the unused factors of its predecessors. Local finiteness and `HasSum`
  are required only on the covered set. The empty set uses an empty family.
