# Guide to Cultivating Complex Analysis: representation

The import list is `Lebl/GuideToCultivatingComplexAnalysis.lean`. Manifest
names are relative to `Lebl.GuideToCultivatingComplexAnalysis.ChapterNN`
or the corresponding `AppendixA`, `AppendixB` or `AppendixC` namespace.
Numbered items keep the book's numbers; `pNNN_lNN` identifies an unnumbered
item by page and line, with a suffix for distinct claims sharing a line.
Each item has a direct PascalCase `abbrev`. Dependencies are source items
in this book; the `mathlib` field lists selected references rather than
every lemma in a proof. See [SOURCE.md](SOURCE.md) for the locator rules.

## Introduction and Chapter 1

- The scalar field for differentiability is explicit. A real differential
  is complex linear exactly when it acts by a complex scalar. `basisOneI`
  orders the two real coordinates; matrix blocks use `Fin n × Fin 2`
  with vector components in the second index. Positive counting numbers
  use `ℕ+`; limit laws also allow an arbitrary initial term at index zero.
  `PlaneDomain` requires openness, connectedness and nonemptiness.
- For the real integral inequality on p. 12, lines 42–56, the Guide
  explicitly uses the step envelopes defined on p. 270. The predicate
  `Chapter01.Riemann.Integrable` asks for step bounds with arbitrarily
  small area gap. `Riemann.integrable_iff` proves equivalence with
  equality of the nonempty envelopes. `Riemann.area` is the lower
  integral. `AppendixB.Step.value` uses interval integrals to evaluate
  finite sums of rectangle areas for step functions alone.
- Proposition 1.1.4 uses `Chapter01.Riemann.componentwise` and
  `Riemann.integral` for the componentwise definition on p. 12.
  On a common refinement, any tag inside each open cell gives the
  same value for both step functions. `Riemann.stepTriangle` adds
  those weighted values using the usual triangle inequality.
  `Riemann.Partition` represents a subdivision by joining adjacent
  intervals and includes the point case. The right-endpoint sum
  estimate `p012_l84` uses induction on these joins. The same
  subdivisions serve the small-arc arguments on pp. 56 and 60.
  The component and vector definitions on p. 12 use the same real
  integrability criterion and integral as the Chapter 3 argument.
  In `p053_l45` the componentwise Riemann integral of the path
  integrand equals the complex interval integral in `Line`.
  `Riemann.integrableOfExtension` only needs agreement with a
  continuous extension on the open cell, allowing arbitrary cut
  values and zero velocities.
- `polar` writes the unit phase on the right. `Arguments` is set-valued
  and empty at zero. `PrincipalArgument` requires a nonzero input, takes
  values in `(-π,π]`, and jumps across the negative axis. A sector requires
  some representative in the indicated interval, not the principal one.
- `RiemannSphere` is `OnePoint ℂ`. `SphereLimit` uses a punctured source
  filter within the given set. At infinity the finite source filter is
  `cobounded ℂ`; an infinite output exceeds every finite radius. `EReal`
  occurs only for comparison. Reciprocal swaps zero and infinity. Partial
  operations use an outer `Option`, distinguishing undefined from a
  defined result equal to infinity. Neither sum nor difference of two
  infinities, the zero-times-infinity product, nor either indeterminate
  quotient is assigned a spherical value.
- The round sphere uses a complex horizontal coordinate and a real
  height. Projection sends the north pole to infinity, including at
  zenith angle zero where the finite cotangent expression is not used.
  `sphereChart` transports the topology. Chord and great-circle distances
  are compared by convergence for arbitrary filters, not identified
  numerically with the ambient product's maximum metric.
- `LFT` is a matrix representative in `GL (Fin 2) ℂ`. Its action on
  `OnePoint ℂ` gives the pole and infinity rules, including affine maps.
  `Psi` uses `[z:1]` and `[1:0]`. The Möbius group is the image in
  permutations, so nonzero scalar multiples act identically. Lines in
  `GeneralizedCircle` include infinity; circles have strictly positive
  radius. `realAxis` denotes the extended real line on this sphere.
- `CrossRatio a b c d` requires `NoThree`. With `[x,y]` the determinant
  of the two lifted columns, the projective pair is
  `([c,a][d,b] : [c,b][d,a])`. `ratio` and `pairRatio` are auxiliary
  evaluators, not partial arithmetic; only a nonzero homogeneous pair
  represents a point. The validity equivalence excludes `(0,0)` and the
  diagonal limit for two infinite entries uses only an eventually valid
  tail. The normalizing map sends the **second, third, fourth** entries
  to **one, zero, infinity**, respectively.

## Chapter 2

- `Holomorphic f U` tests `DifferentiableAt ℂ f z` at every member of
  the open set `U`. Maps are total extensions; only values on the indicated
  set or in the relevant neighborhood matter. The derivative at a single
  point need not extend to any neighborhood. A value of Mathlib's total
  `deriv` alone is not an existence assertion.
- The real differential is `fderiv ℝ`, evaluated on `1` and `I` to form
  `Jacobian`. Coordinate derivatives `X` and `Y` use real line derivatives.
  Their existence is explicit when no real differential is assumed, notably
  for the discontinuous exponential and its conjugate. `Dz` and `Dbar`
  are the two linear combinations, not derivatives in independent variables.
  The polar classification uses connected open radius and angle intervals
  with positive radius. This describes local solutions, not a single-valued
  logarithm on a punctured plane.
- `Biholomorphism` uses `BijOn` and a holomorphic `InvOn` witness.
  Automorphisms form a subgroup of permutations of the subtype: changing
  an extension off the domain does not change the group element. The
  Joukowski branches use strict exterior and punctured interior and both
  exclude the **closed** real segment `[-2,2]`. The two quarter-disc
  images are the right half-plane minus `(0,1]` and the right half-plane.
- A signed angle is its unit phase, in the order first argument minus
  second. `KeepsAngles` compares cosines for nonzero vectors, together
  with the required strict determinant sign in the similarity criteria.
  Zero determinants do not count as regular orientation preservation or
  reversal.
- `OrderedSum` takes the limit of prefixes `range N`. This matters at
  boundary points: ordinary convergence is **not** replaced by `HasSum`
  or absolute summability. `Absolute` and `UniformAbsolute` concern sums
  of norms. A scalar `Radius` lives in `ℝ≥0∞`; the root formula uses its
  extended reciprocal conventions. `Disk` uses strict inequality even at
  zero and infinity. Closed-subdisc estimates, absolute convergence on
  the unit circle and conditional convergence at one are separate claims.
  The inverse-square sequence has zero constant term; `jump n` enumerates
  the sparse exponents starting with the original positive index `n+1`.
- `Expands` uses ordered sums. Inside a positive-radius disc the absolute
  convergence bounds justify passing to `HasFPowerSeriesOnBall` with
  `FormalMultilinearSeries.ofScalars`. `Analytic` requires such an
  expansion locally at every point; `scalarAnalytic` compares this with
  `AnalyticOnNhd ℂ` on open sets. Iterated coefficients use descending
  factorials, and the primitive has zero constant term. The Airy series
  advances by three indices with initial coefficients `a`, `b`, `0`.
- Accumulation in the identity theorem is required **in** the domain.
  `Zeros` is restricted to it and `RelativeSupport` intersects the ambient
  closure of the nonzero set with the domain. Vanishing at all orders
  includes order zero. The affine equation exercise asserts uniqueness,
  not existence.

## Chapter 3

- `Pieces true γ a b` is a finite subdivision by strictly increasing
  endpoints. Each arc has a continuous velocity on its closed interval,
  nowhere zero there, agreeing with the derivative on the interior.
  `p052_l25` recovers the one-sided derivatives. Adjacent arcs share a
  position, not necessarily a velocity. `Pieces false` permits stationary
  points, in particular after holomorphic composition.
- On page 57, `p057_l112` gives a regular path and a strictly increasing
  `Change` from the old traversal to the new one. The change may have
  zero derivative at a critical point. The reparametrized path has a
  continuous nonzero velocity on each closed piece, including one-sided
  limits at its endpoints. The identity theorem is applied on the connected
  trace, so the ambient open set need not be connected.
- `SimpleLoop` tests injectivity on `(a,b]` and identifies the endpoints.
  `Change` allows a continuous strictly increasing or decreasing surjection
  between closed parameter intervals. It need not have a derivative. For
  tangent circles, slot `n : ℕ` represents the book's radius numbered `n+1`.
  Its tile runs from `T (n+1)` to `T n`, with angular sign `(-1)^(n+1)`.
  Velocity at the accumulation end is tested from the right.
- `Line` pulls back the density and multiplies it by complex velocity.
  `RiemannLineBridge` compares this interval integral to Chapter 1's two
  Riemann integrals for continuous trace data, ignoring endpoint changes
  separately on each piece. `GaugePieces` instead applies the gauge
  fundamental theorem to every real linear projection on each closed arc.
  `Gauge.TaggedSum` allows tags at either endpoint. Both ends of each
  cell must lie strictly within the radius assigned to its tag.
  `Gauge.HasIntegral` tests every such sum for a positive gauge chosen
  separately for each tolerance. `Gauge.subdivision` proves existence
  by extending from the supremum of the reachable endpoints.
  The gauge definition does not require absolute integrability.
  The comparison on p. 61 (`p061_l64`) uses the same derivative as
  `p061_l65` and tests Riemann integrability by the step criterion
  of p. 270.
- The real example on p. 74, lines 27–28, uses
  `CosineSeries.wave x = ∑ n ≥ 0, 2⁻ⁿ cos(20ⁿ x π)`.
  `CosineSeries.increment` treats every pair of consecutive grid
  points, including negative indices. The final contradiction uses
  both endpoints, allowing the point under consideration to equal
  one of them.
- `Track U` includes the interval, regularity and image constraint.
  `Chain U` is a list of integer-weighted tracks. `SameChain` compares
  signed integrals for every continuous test on `U`; `Cycle` means
  equivalence to a list of closed tracks. `UnsignedChain` uses absolute
  multiplicities **in the presentation**, not a quotient by `SameChain`.
  `PolygonSum` records a finite succession of segments in `U` with the
  specified endpoints and integral, allowing an empty join at a point.
- `Triangle` is a real convex hull. Containment tests include the filled
  triangle; `Around` follows the three vertices in order. Degenerate
  triples reduce to segment identities. `Rectangle` includes the interior;
  the positive rectangular Morera tests start at the lower left and use
  two complementary `wedgeIntegral`s. Circles use increasing angle for
  positive orientation. A clockwise circle negates the integral.
- `transform` divides the circle integral of the Cauchy kernel by `2πi`.
  Its evaluation points lie strictly inside the circle. The closed-disc
  continuity version needs holomorphy only in the open disc. The disc mean
  uses iterated polar integrals with the radial Jacobian. Taylor coefficients
  divide iterated derivatives by factorials, starting at order zero.
  The domain gives a lower bound on the convergence radius. For any smaller
  positive radius `r`, the derivative norm is eventually below `n! / r^n`,
  with a starting order depending on the function. Estimates at a fixed
  order also use a size bound on the function.
- Compact convergence means uniform convergence on every compact subset,
  not necessarily on the entire open domain. The Laplace truncation uses
  a real upper endpoint tending to infinity. Boundary data of a Cauchy
  transform need not be its interior limits: conjugation gives the wrong
  limits, and the uniform boundedness argument gives failure of a limit.
- `Shift a z = (z-a)/(1-conj a*z)` sends `a` to zero; its inverse on the
  disc is `Shift (-a)`. The finite product formula first clears denominators,
  then rules out denominator zeros throughout the domain. A list retains
  multiplicities. The distinct-zero estimate uses a finite set. Schwarz–Pick rigidity
  requires two distinct points in the distance equality, but only one
  point in the derivative equality.

## Chapter 4

- Figure 4.7 specifies a traversal around two punctures without an
  analytic parametrization. The representative in `p111_l76` follows
  a semicircle upstairs, a circle about −2, the reversed semicircle
  and the reflected circle in reverse. Projection by `w ↦ w²/2 − 1`
  gives the two turns and their opposites on the printed punctured
  plane. This choice allows the forward and reverse paths to overlap.
  The obstruction uses uniqueness of lifts along the two sides of the
  rectangle and allows the base point to move.

- `Slit` omits the closed nonpositive real ray. The principal logarithm
  is normalized at one. `Logs z` is a set, not a selected branch: it is
  the exponential fiber over `z`, empty at zero. For a nonzero direction
  `a`, the branch with cut along the ray through `a` uses
  `log (-a) + log (z / -a)`. `LogBranch p U L` requires both the translated
  reciprocal derivative and `exp (L z) = z-p` on `U`. A continuous lift
  along a curve retains its chosen initial value, not necessarily the
  principal value on returning to the start.
- `Winding A p` normalizes the integral of `1 / (z-p)` by `τ = 2πi`.
  Its value is used off the trace. It lives in `ℂ`; the integrality
  argument for cycles interpolates endpoint sheets by a polynomial.
  This avoids requiring a different closed representative to miss the
  pole. Positive circles contribute one on the inside;
  an annular boundary subtracts the inner circle. At a downward crossing
  of the negative real axis the principal argument jumps from `π` to
  `-π`, adding one turn to the lift. The ordered crossing times include
  both ends of the path, so `k+1` visits give `k` turns.
- `NullIn` and `Homologous` compare indices outside the designated set.
  `H1 U` is the additive subgroup of profiles on `Uᶜ` realized by cycles,
  with a surjection and an equality criterion for the classes. `Simply`
  includes the nonempty connected open domain condition. Its spherical
  complement test uses the one-point compactification, with index zero
  at infinity. The converse `p102_l66` (p. 102:64–69) is placed with
  its deferred proof in §6.3.3 (p. 163:52–61), so Chapter 4 need not
  import the later surrounding-cycle construction. `ContractsLoops` is
  a distinct condition on continuous loops. Chapter 4 derives `Simply`
  from it. The converse `p113_l04` (p. 113:4–10) is placed in Chapter 6
  with Corollary 6.3.5, where a proper domain has disc coordinates.
- `Ann p r R` uses strict inequalities, a real inner radius and an outer
  radius in `WithTop ℝ`. `Bilateral` takes independent ordered limits
  with indices `n` and `-n-1` for `n : ℕ`. `Normal` gives summable bounds
  on each compact set for each tail. Only after absolute convergence
  is the integer sum interpreted as an unordered sum. Circle moments
  divide by `τ` and use the power `-n-1` to extract mode `n`. The
  primitive series needs `c (-1) = 0`, not a chosen logarithm on the
  annulus. That mode contributes zero.
- `FreeHomotopy` uses `ContinuousMap.HomotopicWith` on a fixed interval.
  Endpoints coincide on each slice but the base point can move. For a
  continuous loop, `AngleIndex` measures net lifted argument in turns;
  for an open regular path the normalized integral also includes the
  imaginary correction from the change of log modulus. `RegularSlice`
  additionally requires Chapter 3 regularity. The construction translates
  nearby loops to align base points, then sweeps a bent bridge across
  them. A retracing pair of arcs realizes zero turns without a constant
  regular path.
- `Filled A` consists of off-trace points of index one. `UnitCycle`
  allows only zero and one off the trace. `ShortGreen` denotes the
  scalar `dz` identity with factor `2i` and barred derivative; the mixed
  formula uses `-2i` times `Dz G - Dbar F`. Area is planar volume.
  `areaKernel f z w` divides by `w-z`; the pole is negligible, and
  excision removes a closed disc and subtracts its positive circle.
  The proof of `scalarGreen` uses a smooth cutoff near the compact
  trace and filling and proves a whole-plane kernel formula by polar
  integration. Its Fubini bound truncates the simple pole to the compact
  set of all differences of support and track points. This handles all
  integer chains satisfying the index condition, including overlapping
  arcs. The singularities on the trace are negligible by the area formula
  for maps with zero determinant.
- Exercise 4.7.5 uses an extension of the continuous boundary data
  from the closure to the plane. Its derivatives outside the open set
  play no role. In `Collar.Cut`, the cutoff is zero near the specified
  trace and one at points at least the specified distance away. A
  rescaled bump has derivative of order `1/r` supported on a disc of
  area `4πr²`, so its contribution is bounded by a constant times `r`.
  Bisection keeps the sum of the radii bounded on each regular arc.
- In Exercise 4.7.7 the inverse parameter on a closed regular arc
  comes from §3.1. A real continuous extension of that coordinate
  is used only to describe open neighborhoods. Reversing or shifting
  an arc and joining at first return preserves piecewise regularity.
  The endpoint count concerns a fixed finite subcover. The maximal
  arc need not maximize length.
- `PiecewiseBoundary` requires a bounded open set with a finite disjoint
  family of simple regular loops as frontier, and approach to each
  frontier point from outside the closure. This excludes a disc with
  an interior circle removed. `GraphPiece` permits either coordinate
  as parameter, using separate endpoint velocities at corners.
  `OrientedBoundary` specifies the trace and the index conditions, not
  a construction of the signed loops. The local two-sided hypothesis
  used in the component arguments remains separate from the graph charts.

## Chapter 5

- `ZeroOfOrder f p k` requires a positive natural order and an analytic
  germ with `analyticOrderAt f p = k`. An identically zero germ has
  infinite order and is not a zero of any specified finite order.
  The local power coordinate is restricted to a neighborhood where it
  is biholomorphic. `SimpleZero` and `SimplePole` mean order one.
- `Isolated` uses differentiability on a punctured neighborhood, with no
  condition on the assigned value at the puncture. `Removable` is agreement
  there with an analytic germ, `Pole` requires escape to the cobounded
  filter, and `Essential` excludes both alternatives. `PoleOfOrder`
  uses the least exponent that makes the cleared germ bounded.
  `InfinityGerm` uses inversion of the variable; `ResidueAtInfinity`
  also includes the differential factor `-1/z²`.
- `WithPoles f U S` keeps the relatively closed discrete pole set `S`
  explicit. `SphereExtension` assigns infinity at its points. The source
  and target charts in `SphereHolomorphicAt` independently allow infinity.
  The rational representation uses polynomial pairs without a common
  finite zero, evaluated projectively. The constant infinity map uses
  `[1:0]`; the value at infinity is specified by a limit.
- The two Picard statements say that the complement of the relevant
  image is a subsingleton. The omitted-pair argument lifts the normalized
  map first through the exponential, then through hyperbolic cosine.
  `omissionBound` controls its derivative using an image-disc estimate.
  At a puncture the lift is taken on discs in a logarithmic parameter,
  not on the whole punctured disc. The resulting bounds on arbitrarily
  small circles extend across intervening annuli by the maximum principle.
- `coeff` takes the right-hand limit of the Chapter 4 circle moments.
  Stability on small positive radii identifies it with the Laurent
  coefficients. `Res` selects mode `-1`. The residue formula requires
  a cycle homologous to zero in the specified open set and excludes
  every listed singularity from its trace. `BromwichValue` records the
  symmetric vertical limit divided by `τ`, nonnegative time and
  analyticity on and to the right of the line. It asserts convergence
  for the specified value, not a general inversion theorem. The
  real-line exercises take independent lower and upper endpoint limits.
- `Good f` consists of analytic, nonzero points. `core A` contains the
  trace and the off-trace points of nonzero winding. The argument principle
  assumes the trace lies in `Good f` and proves finiteness on the core,
  without a global finiteness assumption. `support` converts the finite
  exceptional set to a `Finset`; its fallback on an infinite set is not
  a divisor count. `multiplicity` uses the signed meromorphic order,
  positive at zeros and negative at poles. Weighted sums retain both the
  order and winding number. Unit-index counts use `Filled A`.
- The translated-root criterion quantifies over **every** omitted center.
  One branch eliminates winding about its own center by contracting the
  antipode-free lifted loop. The inverse-limit argument uses `invFunOn`
  only on the target domain and does not require bounded domains.
  `twoSheets` allows the two labels to coincide exactly at a double
  root; holomorphy is asserted for their symmetric functions, not for
  an arbitrary ordering.

## Chapter 6

- `PointBound` allows the norm bound to depend on the argument, while
  `JointBound` puts one bound before both quantifiers. Both apply to
  indexed families in a normed additive group. For countable selection,
  `proposition_6_1_2` uses a proper target so that bounded sequences
  have convergent subsequences, as in the printed case of ℂ.
  The p. 150 proof of `proposition_6_1_4` works for indexed families
  between pseudometric spaces with compact domain. The general
  uniform-space version remains available as
  `CompactUniformSpaceEquicontinuity`.
  For the compact theorem, `p149_l05` restricts the diagonal selection
  to an arbitrary countable subset. The proof uses
  `UniformCauchySeqOn` on the whole space to recover uniform convergence.
  In Exercise 6.1.9, `HasDerivWithinAt` on [0, 1] permits the one-sided
  endpoint derivatives. The limit is a continuous map on that subtype.
  The local function `rationalPeak` takes the natural index and a point
  of [−1, 1]. Exercise 6.1.10 uses its values at positive indices.
  For Exercise 6.1.13(a), `rotatingWave` takes a real phase
  and an argument in [0, 1]. The sequence uses the positive integers
  as phases. The hint uses `Real.Angle` for the additive circle
  of period 2π and `unitPhase` for the corresponding complex number.
  Part (b) uses the same wave for the prescribed real phase δ and
  explicitly requires the selected indices to be positive and increasing.
  Positive indices use `n+1` or a strictly increasing selection of positive
  frequencies; the sine obstruction even permits an initial zero frequency.
  `layer U n` uses radius `n+1` and boundary clearance `1/(n+1)`. The
  full plane uses closed balls, not distance to the empty frontier.
- `NormalFamily S U` includes openness and holomorphy. Sequences in `S`
  have a single subsequence with `CompactLimit` from Chapter 3; the limit
  need not belong to `S`. Compact-open closure uses restrictions in
  `C(U,ℂ)` and its elements have holomorphic representatives. Local
  bounds use open discs; a separate shrinking result controls the closed
  discs used for contour estimates. The area class requires integrability
  as well as a strict bound, since a total integral alone can be zero
  for nonintegrable data.
- `Candidates U p` need not be onto. `RiemannMap U p f` requires a
  biholomorphism, `f p = 0` and `deriv f p` equal to a strictly positive
  real number embedded in `ℂ`. Uniqueness means `EqOn` on `U`, not
  equality of arbitrary extensions. `align` is the explicit disc shift
  and unit complex multiplier determined by the original derivative.
  Exercise 6.3.2 gives closed formulas: the final multipliers for the
  strip, quadrant and upper half-disc are `1`, `(1+I)/√2` and `-1`.
  The existence proof uses the universal square-root condition before
  specializing it to `Simply`. Properness is explicit in the mapping
  theorem, not in the topological disc result.
- `pieces` lists connected components by their points. `outside p K`
  uses the sphere chart with pole `p ∈ K`; the original infinity becomes
  zero. The finite disc-union and simultaneous translated chart results
  are separate from the cycle argument, which needs only those components
  meeting the transformed compact obstacle. Clockwise pullbacks use
  negative chain coefficients. Their indices are differences of inclusion
  indicators, including when the query is the pole of the inversion.
  `surrounds U K W` records the actual trace in `U \ K` and permits a
  containing path domain `W`; take `W = U \ K` for the lemma itself.
  The alternative construction in `SquareGrid` uses all integer
  lattice cells of a fixed mesh whose closed squares meet the compact
  set. It keeps the oriented exposed edges as the actual chain. Pairing
  tracks at common endpoints proves the cycle condition without adding
  any connecting paths to that chain. The computation of the index
  applies to every point off its trace, including deleted edges.
  In 6.3.13, no neighborhood of the limiting singleton excludes the
  other points. The lemma separates components only after the finite
  enlargement, which absorbs a tail into the same piece as the limit.
  `UnitCycle`, `NullIn`, `Filled` and the multiplicity count are the
  earlier chapter notions, not new topological or area conventions.

- In §6.3, Remark 6.3.6 (printed and PDF p. 160, lines 15–19),
  `PerfectQuotient.Frames` has the subspace topology of the product
  of real lines. The relabeling action is free and finite. Covering
  monodromy identifies the fundamental group with the opposite group,
  which inversion identifies with the original group. Integer chains
  are free abelian combinations of paths with the terminal vertex
  minus the initial vertex as boundary. A triangle filling is recorded
  as an endpoint-fixed homotopy of two consecutive edges to the third,
  using a square with the left and right sides collapsed to vertices.
  `PerfectQuotient.fill` shows every cycle is a sum of these boundaries.
  No planar winding number is assigned outside the plane.

- Remark 6.3.3 (printed and PDF p. 158, lines 34–35) uses
  `SmoothBoundary.GraphAt`. In the coordinates `p + c * z` with
  nonzero complex scale, the domain locally lies strictly above a
  smooth graph through the origin. For each positive integer N the
  supplied `p158_l34_flatten` gives a smooth map F tracing this graph
  on the real axis. Its differential at zero is complex multiplication
  by a nonzero number. Near zero, Dbar F is a smooth multiple of
  (Im z)^N and the absolute vertical gap from the graph at Re F(z)
  is at least |Im z| / 2. This step concerns the coordinates only.

- Remark 6.3.3 (printed and PDF p. 158, lines 35–37) uses
  `AnalyticBoundary.GraphAt`. After translation and a nonzero complex
  scaling the domain is locally the strict epigraph of a real analytic
  function vanishing at zero. The graph can be oriented either way.
  `AnalyticBoundary.straighten` proves the upper half-disc description.
  `remark_6_3_3_analytic` applies to any biholomorphism onto the unit
  disc. Its extension is defined on an open neighborhood of the
  closure, with no assertion of global injectivity there.

- Remark 6.3.3 (printed and PDF p. 158, lines 31–34) uses
  `JordanBoundary.JordanCurve`, the range of a continuous periodic
  parametrization that never repeats within one period. The period is
  normalized to one. This formulation requires no derivative or chart
  on the boundary. The proof of `remark_6_3_3_jordan` applies to every
  biholomorphism from the domain onto the disc. Its extension agrees
  with the given map on the domain and is continuous on the closure.

- Remark 6.3.2 (printed and PDF p. 158, lines 26–30) uses a bounded
  polygonal domain with a simple closed boundary and a finite set V
  of marked vertices. At each boundary point p the interior sector
  has angle aπ, where 0 < a < 2 and a = 1 off V. In `Polygon.Corner`
  the upper half-disc maps to the sector by t ↦ p + u(−it)ᵃ. On the
  real diameter the two rays are outside the open domain. The
  coordinate u controls orientation and scale.
  For the normalized Riemann map f taking p₀ to zero, let F be its
  continuous extension. The prevertices are ξ = F(p) for p in V.
  `Polygon.formula` integrates the product of (1 − z/ξ)^(a − 1)
  from zero to the argument along a segment, multiplies by a nonzero
  constant and adds p₀. All bases lie in the right half-plane.
  `remark_6_3_2` proves existence of these parameters and the two
  inverse identities. Lebl gives no numerical parameter algorithm.

## Chapter 7

- `Harmonic u U` specializes `InnerProductSpace.HarmonicOnNhd` to
  `u : ℂ → ℝ`. On an open set it is equivalent to real `C²` regularity
  and vanishing Laplacian. On a closed disc it asks for harmonicity
  in a neighborhood, **not** merely continuous boundary values.
  `Dirichlet U f u` separately states continuity of the trace on the
  frontier, continuity of `u` on the closure, harmonicity in `U` and
  pointwise boundary agreement. Equality of solutions is `EqOn`.
- `slope` is twice the Wirtinger derivative. Real-part lifts are
  holomorphic maps to `ℂ`; `HarmonicConjugate` is a relation between
  two real functions. The series stores the coefficients of half a
  normalized lift. `paired` adds a term and its conjugate even at
  index zero, so the book’s single constant is `2*c 0 = u p`. Higher
  positive frequencies are unchanged. For the wave-equation remark,
  `z.re` is position and `z.im` is time.
- `Density` includes `1/(2π)` and integrates against `dt`. Mathlib’s
  `poissonKernel` is instead integrated with `Real.circleAverage`,
  which supplies the normalization. `symmetricAverage` moves the
  angular interval to `[-π,π]`. For the tail bound the empty angular
  set has supremum zero in the nonnegative convention. `extension`
  uses the given data on the rim; `ComplexPoisson` treats the two
  real coordinates separately. The area mean divides by `π*r²`.
  `HalfPlaneIntegral` uses the whole real line and the Cauchy density
  with factor `1/π`, and returns the actual trace at height zero.
- The integrable trace remark uses `CircleIntegrable` on an actual
  representative so continuity at a specified point makes sense.
  A local bound on the derivative of the complex kernel controls
  differentiation against the trace. The boundary estimate uses the
  full angular L¹ mean of the oscillation to control the far arc.
- Jump and log series use index `n : ℕ` for the book’s `n+1`; the
  first geometric weight is `1/2`. For Exercise 7.2.10(a) the threshold
  sequence is arbitrary. An enumeration of the rationals in [0, 1]
  therefore has a jump at each rational in (0, 1]. For that enumeration,
  the steps stay constant to the right of 1. The
  local Riemann conclusion uses `Chapter01.Riemann.Integrable`.
  The jump primitive agrees with `Chapter01.Riemann.area` on each
  initial subinterval by `Chapter01.Riemann.area_eq_intervalIntegral`.
  Compact convergence and compact escape are quantified over every
  compact subset of the open domain. For Harnack comparison the class
  is nonnegative, whereas `Martin` requires strict interior positivity.
- The punctured-domain formula is `u = g - C*log ‖z-p‖` with `C ≥ 0`;
  its flux uses the *negative* radius times the normalized mean of
  the outward derivative. Odd reflection uses continuous zero trace.
  The finite-exception results impose continuity only off the listed
  boundary set; uniqueness only needs boundedness of the difference.
- `Value = WithBot ℝ` includes minus infinity, not plus infinity.
  Upper semicontinuity is relative; the limsup criterion includes
  local boundedness above because `Value` is only conditionally
  complete. `Superharmonic` encodes the negative in the dual order.
  The counterexample `p189_l08` uses finite real values, with center 0,
  radius 1 and angles in [−π, π]. Its Riemann predicate uses the
  Guide's lower and upper step bounds, including values at cuts.
  `UpperMean` takes the infimum of normalized real continuous
  majorants. `StepUpperIntegral` and `angularSteps` use bounded
  step functions with finitely many exceptional points. The angular
  comparison tapers near both the jumps and the argument cut. No
  real-valued default integral stands for a divergent negative part.
  For bounded-above traces `lebesgueMean` takes the infimum over
  Lebesgue means of `max(f,-n)` for natural `n`, with bottom treated
  as `-n` before integration. Lipschitz upper approximants give both
  integrability of each truncation and agreement with `UpperMean`.
- `WeightedSum` uses the summable finite branch or bottom under the
  compact upper bounds of 7.4.12. `LogPotential` returns bottom at
  every listed atom before using `Real.log`. The dense-null hint
  uses summable areas of shrinking balls. Perron competitors are
  upper semicontinuous on the closure and subharmonic inside, with
  the prescribed boundary inequality.

- In §7.4 (printed and PDF p. 194, lines 14–24),
  `Perron.Minorant` uses real functions continuous on the closure
  for the construction. `Perron.harmonic` needs no boundary barriers.
  `p194_l14` uses `Perron.Barriers` for the two signs of the datum
  to attain the required boundary values. The larger supremum ranges
  over the original `WithBot ℝ` class from Exercise 7.4.15.
  `perronUnderExteriorDiscCondition` gives a geometric sufficient
  condition by scaling a logarithmic potential centered outside the
  closure. No simple connectivity assumption enters either result.

- For the Poisson kernel remark in §7.2 (printed and PDF p. 175,
  lines 15–20), `p175_l15` represents solutions against harmonic
  measure at a chosen interior point. The frontier is compact, so
  continuous boundary functions on the subtype have compact support.
  `HarmonicMeasure.RegularBoundary` requires barriers as in §7.4 and
  follows from `Perron.logarithmicBarrier` for exterior discs.
  For each interior point its kernel is a measurable density defined
  up to a null set. No joint continuity of this version is claimed.
  In `arclengthPoissonFormula` the boundary is parametrized by the
  inverse chart on the circle and the arclength element is its speed
  times the angular element. This second proof requires a nonzero
  complex derivative of the inverse chart along the circle.

## Chapter 8

- Source index `n = 1, 2, …` is `i + 1` for `i : ℕ`. `prefixProd`
  uses `Finset.range N`, including the empty prefix. `orderedProd`
  uses the limit of those prefixes and permits zero. The alternate
  nonzero-limit and nonzero-tail conventions are separate. The log
  criterion in 8.1.4 also uses ordered prefixes, not `Summable`.
- Absolute products use real factors `1 + ‖a i‖`. `normalProduct F U`
  applies uniform convergence of this majorant on **each** compact
  subset to `a i = F i - 1`. `prodValue` is the unordered `tprod`;
  `prodExists` and `prodLimit` justify that use. Replacing an omitted
  factor by one preserves the indexing and avoids division at zeros.
- A divisor assigns a natural order to every point; zero means absent,
  positive means a zero of that order. `sparse` uses punctured
  neighborhoods at **every** point of the open set. `enumCopies`
  indexes one slot per copy and pads unused slots. In the plane the
  pad is zero, represented by the constant unit factor, and the
  origin gets its own power. In a proper open set the pad lies outside
  the set. The collar and escaping factors are interleaved; the
  collar uses the ratio to a nearest exterior point. No convergence
  or order statement is inferred from a default value of `ncard`.
- The two signs of a nonzero integer have separate summable families
  of deviations. Pairing cancels the exponential corrections. The
  cosine product uses translation by half a period of the zero lattice;
  the hyperbolic sine product uses an imaginary argument. The rectangle
  is counterclockwise starting at the lower right. Its contour identity
  distinguishes the two positions of the moving poles. For fixed
  nonintegral `z` all sufficiently large rectangles surround them,
  so finitely many exceptional contours do not affect the limit.
- `WithPoles` and `SphereExtension` separate finite values from infinity.
  A fraction represents a continuous sphere-valued map where the
  denominator is nonzero, and hence determines its extension. The
  fraction-field description uses pairs modulo equality of cross
  products on the domain, not pointwise division with zero denominators.
  The natural boundary construction uses finite nets inside shrinking
  collars of the unit circle and simple zeros on their union.

## Chapter 9

- `XY` is the class generated by the two real coordinates and complex
  constants under sums and products on a compact subtype. Otherwise
  polynomials are `ℂ[X]`. `Near` asks for a single approximant at each
  positive tolerance on the entire specified set. `CompactLimit` uses
  one sequence for all compact subsets; the indicator and floor examples
  use pointwise limits instead. The slab construction uses the real
  coordinate first and rotates to obtain the real-axis indicator.
- `outside K` is the complement of `finPt '' K` in `OnePoint ℂ`,
  so it always includes infinity. `meets K S` tests every component
  there. For **compact** `K`, a finite point lies in infinity's component
  exactly when its component in the **plane** complement `Kᶜ` is
  unbounded. `fill U K` retains the spherical complementary components
  reaching `outside U` as the new complement. `Exhausts` includes
  capture of each compact subset, not merely a setwise union.
- `Rat S` uses rational expressions generated by constants, reciprocal
  factors for allowed finite poles, and the coordinate only when infinity
  is allowed. Pole locations are permissions, not demands; `actualPole`
  additionally enforces a genuine singularity in the single-pole lemma.
  `Simple S` uses linear combinations rather than products, the simple
  partial-fraction form with at most a linear term at infinity. Totalized
  inverse values at poles are never used to estimate approximation error.
- `PolynomialHull` and `TestHull` quantify over all upper bounds, so
  the empty set needs no maximum. The polynomial test agrees with the
  supremum norm on compact sets. The affine test uses real values, not
  absolute values. Polynomial convexity of a set is containment of
  the hulls of its compact subsets.
- `DataAt` has positive order and a nonzero top coefficient. `PolarSum`
  starts at inverse power one; matching means an analytic remainder.
  More general isolated singularities use `regularOff` and the same
  subtraction. The sparse set is partitioned by first entry into a
  compact exhaustion, with shell zero corresponding to the first shell.
  The initial correction is zero; later errors on the preceding compactum
  are below `2⁻⁽ⁿ⁺¹⁾` for shell index `n`. A local remainder erases just
  one summand from its unique shell.
- The unordered sum over the integers uses `Summable`; the symmetric
  order uses the separate central pole and `cotPrefix` from Chapter 8.
  The geometric correction for a positive integer `n` has `2n²` terms.
  In 9.4.6 the multiplicity function has support exactly the prescribed
  sparse set. Integral periods on closed tracks make the exponential
  of a path integral independent of the track; the resulting function
  is extended by zero at each specified point.

## Chapter 10

- `Mirror` keeps the closed upper side of a conjugation-invariant open
  set. A rectangular Morera argument cancels the common edge. The
  triangle subdivision and small vertical translation are separate
  claims. `Chart` includes the whole real slice and injectivity on its
  **complex** domain. A regular real parametrization alone can return
  to an interior point at an excluded endpoint. For circle reflection
  a rotated Cayley coordinate straightens the seam. The outer formula
  uses inversion in both source and target, with reflected zeros tracked
  by `WithPoles` and sent to infinity by `SphereExtension`.
- Smoothness up to a boundary means `ContDiffOn ℝ ∞` on the closed
  set, not extension as an analytic germ across it. The half-plane
  example uses the root normalized at one. Negative exponential decay
  dominates every power of the reciprocal root. The general convex
  extension criterion uses local bounds on iterated real Fréchet
  derivatives, in operator norm, separately for each order.
- A `Trace` is a continuous complex-valued map on `unitInterval`.
  `Continues` records discs centered at the moving point; `GermPath`
  records equality on neighborhoods via `EventuallyEq`. The two
  descriptions agree for an initial neighborhood. `Chain` stores
  finite, strictly advancing closed time intervals newest first.
  A `BrokenLine` uses affine pieces with nonzero velocity; coinciding
  endpoints can be joined by two short pieces.
- Uniqueness on **one path** compares representatives at the same
  time. `Everywhere` requires existence on **every** path in the
  target from the chosen point. `Unrestricted` also includes both
  domains, inclusion and initial holomorphy. The reciprocal-root
  example separates this from reaching each point on some path.
  `FixedHomotopy` keeps both endpoints fixed throughout a jointly
  continuous square. Monodromy first identifies terminal germs,
  then glues them; global uniqueness is `EqOn` the larger domain.
- `Cover` requires a common inverse neighborhood for all preimages,
  not just a separate local inverse at each point. The sheet
  descriptions are related in both directions. `Universal` adds
  Chapter 4's homological simple connectedness of the source.
  Factorization and uniqueness concern **given** covers. Picard
  excludes a plane source when two values are missing; Riemann
  mapping normalizes an existing proper simply connected source.
  Neither constructs a cover of an arbitrary domain.

- In the footnote on p. 229 the topological cover uses
  `Path.Homotopic.Quotient` with both endpoints fixed. A neighborhood
  for the semilocal condition only requires its based loops to contract
  in the ambient space. Openness in the total space means that one may
  append every path in some small neighborhood of the endpoint.
  The fundamental group acts by prepending a reversed loop because
  multiplication uses composition order. The covering projection
  forgets the path class and retains the endpoint.

## Appendix A

- Appendix A has its own numbering, source spans and exercise order.
  Direct references point to the corresponding declarations in
  `Lebl.BasicAnalysis1.Chapter07`, not to the whole chapter. The manifest
  lists local mathematical dependencies; the right-hand sides in the
  appendix modules identify the external declarations. Reuse does not
  imply verification.
- The local predicate `definition_A_1_1` checks the four laws on a
  proposed real-valued distance. Example A.1.2 verifies each law
  directly for |x − y|. With a fixed metric we use `MetricSpace`,
  subtype metrics, `Metric.ball`, `Metric.closedBall`, `closure`,
  `interior` and `frontier`. A bound needs an actual center in the
  ambient type. Diameters use `Metric.ediam`; Hausdorff separation
  is asserted for **nonempty compact** sets, not arbitrary bounded sets.
- In Exercise A.1.5, `NonemptyBoundedSet` uses the Guide's own center
  bound. Enclosing each set in a closed ball gives the boundedness
  needed to prove finiteness of the extended Hausdorff distance.
  `directedDistance` takes the supremum of point-to-set distances,
  and `symmetricDistance` takes the maximum in the two directions.
  The identification with Mathlib's real Hausdorff distance uses
  both nonemptiness and boundedness.
- Exercise A.1.4 uses `IntervalFunctions 0 1` for the weight and
  the two functions, with strict positivity of the weight at every
  point. Mathlib's interval integral takes an integrand on ℝ.
  In `weightedDifference` we therefore evaluate all three functions at
  the projection onto [0, 1]. The projection is continuous and
  `Set.projIcc_val` shows that it fixes each point of the interval.
  No choice of values off the interval is required from the reader.
- For Exercise A.1.8, `ContinuousDerivativeGraph` records a continuous
  function on [a,b] together with its continuous derivative. The
  derivative is taken within the interval, so the endpoint values
  are one-sided. The exercise leaves the ordering of the endpoints
  implicit. We use the book's existing convention `a < b` because a
  derivative taken within a singleton is not uniquely determined.
  The proof establishes that equality of the functions implies equality
  of the recorded derivatives, then restricts the sum metric to the graph.
- Euclidean coordinates use `EuclideanSpace ℝ (Fin n)` and `WithLp.toLp`.
  Lemma A.1.3 works directly with the coordinate functions `Fin n → ℝ`.
  The finite sums include the case of a zero vector.
  In Example A.1.4, `EuclideanSpace.dist_eq` supplies the coordinate
  formula. The proof of the triangle inequality expands the square
  and uses the Guide's finite Cauchy–Schwarz inequality.
  Example A.1.5 uses the ordered pair of real and imaginary parts
  as a vector in `RealCoordinates 2`.
  The product metric in A.5.3 is the maximum. Plane examples expressed
  on `ℝ × ℝ` use the same coordinate topology as the Euclidean plane
  (A.3.10). Connected and disconnected both require nonemptiness.
  Path connectedness is used as a sufficient condition, not a converse.
- Index `j : ℕ` denotes term `j + 1`; in particular `recip j` starts
  at one and the seventh-term tail begins at index six. Subsequence
  indices are strictly increasing. An ambient cluster point need not
  be a member of the set. Limits use punctured sequences of subtype
  elements; continuity at a point of that subtype needs membership.
- Compactness uses finite subcovers. Cover radii refer to **ambient**
  balls, including in A.4.12 on the positive integers inside `ℝ`.
  A.4.16 allows every radius strictly between zero and one. Cauchy
  behavior is distinguished from the topology by comparing two
  real-line distances.
- In Example A.1.7 the arccosine formula specifies the angle between
  the two radii. Antipodal vectors have angle π even though they
  determine the same unoriented line. The metric laws here concern
  angular distance. The ambient Euclidean space supplies the unit sphere.
- Definition A.1.9 uses `MetricSpace.induced` for the inclusion
  `Subtype.val`. The four laws in Proposition A.1.8 use the ambient
  distance evaluated at those underlying points.
- The discrete distance `UnitOffDiagonal` takes two points as inputs.
  It can be compared with the usual distance on ℝ without changing
  the ambient metric instance.
- Continuous real functions on closed intervals carry uniform distance.
  In Example A.1.6, `IntervalFunctions a b` uses the domain `Icc a b`.
  If b < a, this space has one function and the real supremum of
  the empty range is zero.
  The noncompact unit-ball and derivative examples use `a < b`.
  `Jet` retains the continuous derivative with one-sided endpoint
  derivatives. The kernel operator uses the same Riemann integral
  and endpoint restriction as Basic Analysis I; A.5.17 bounds each
  kernel row before integrating. Real Lipschitz constants may be
  enlarged to a positive one before dividing by the bound.

## Appendix B

- Source-numbered aliases reuse Basic Analysis I, Chapters 5–7, and
  Basic Analysis II, Chapters 8–10. In particular B.3.13(e) is II.8.5.8(f), not its openness part.
  Sequences starting at one use `n + 1` (`idx n` in real arithmetic).
  Mesh sizes use `n` itself with `0 < n` or an eventual positive tail.
- `PW` and `UC` retain the subset. The extended uniform norm uses
  `ℝ≥0∞`, including for differences of unbounded functions. For bounded
  maps a discrete topology on the domain imposes no continuity
  restriction. On continuous maps we use the actual domain topology.
  `DetectsAtZero` allows any countably generated filter, including
  the image of a metric neighborhood filter under inclusion. The
  continuous peak argument needs a metric on the domain, unlike the
  single-point indicators. One evaluation suffices on an indiscrete
  domain, which explains the qualification in the coverage ledger.
- `Step` records a finite concatenation with arbitrary cut values. For
  bounded functions the envelopes agree with the closed-cell Darboux
  extrema. `RI`, `Has` and `area` are the proper Riemann conventions;
  bounded open slices extend by zero at the endpoints. The continuous
  Fubini proof bridges both iterated integrals before using product
  integration. B.2.2 transposes the exceptional slice; B.2.3 cuts off
  only the outer variable. B.1.13 uses Lebesgue integration instead.
- Derivatives on closed intervals are relative at the endpoints. `Jet`
  uses the sum of the two uniform distances on a nondegenerate interval.
  Without continuity of the derivatives B.1.15 still yields a derivative
  of the limit, but not necessarily a continuous one.
- Real coordinate vectors carry the Euclidean norm. On open sets total
  derivatives are ambient continuous linear maps; the matrix entries
  are scalar line derivatives along standard axes. The closed-ball
  correction estimate is written after multiplying by the inverse
  operator norm. The signed polar radius is unrestricted until the
  sector bijection, which takes positive radius and angle in `[0,2π)`.
- B.3.18 formulates separate real and complex polynomial inverse
  questions using finite monomial sums and a **constant** nonzero
  determinant. The inverse germs and one-variable polynomial argument
  are distinct from both global questions and the unsupported claim
  about higher-dimensional counterexamples.

## Appendix C

- The scalar conventions use Chapter 1's real embedding and `Complex.I`,
  `ℕ+` for counting, `ℤ` for signed integers and the range of the cast
  `ℚ → ℝ` for the rational points of the real line.
- Complements are relative to the argument type. `BoundarySet` is
  `frontier`; `PositiveBoundaryPath U γ` tests the singleton chain
  `[(1, γ)]` against Chapter 4's oriented boundary of the open region
  `U`. This distinguishes a counterclockwise traversal from its trace
  without claiming every frontier has such a path.
- For `f : X → Y`, images and preimages use sets, including `f ⁻¹' {y}`
  for a fibre. Only a bijection supplies the inverse function `Y → X`.
  Restriction uses the subtype `S` and the anonymous map `fun x ↦ f x`.
  A bar at a point on a partial instead evaluates Chapter 2's `X f p`,
  the real line derivative in direction `1`. This is notation, not an
  assertion that the derivative exists.
- The upward and downward arrows use `𝓝[<] a` and `𝓝[>] a` respectively;
  neither admits the endpoint or requires a monotone sequence.
  `OneBasedLimitByShift` transports `atTop` along `j ↦ j.succPNat`,
  relating the positive indices to Appendix A's zero-based storage.
- The definition mark introduces a name using `:=` in a `def` or
  `abbrev`. It is not a new relation. By contrast, identical functions
  are equal by `funext_iff`.
