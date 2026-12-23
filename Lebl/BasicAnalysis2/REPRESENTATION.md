# Basic Analysis II: representation

`Lebl/BasicAnalysis2.lean` imports the book modules individually. Names in
the manifest are relative to `Lebl.BasicAnalysis2.ChapterNN`. Numbered
items retain Lebl's numbering. `pNNN_lNN` identifies an unnumbered item
by page and extraction line. PascalCase names are direct `abbrev` aliases.
The ledger records source items rather than internal lemmas or aliases;
dependencies name other records in this volume. `mathlib` lists selected
library references, not a complete import graph. The edition and locator
conventions are in [SOURCE.md](SOURCE.md).

## Chapter 8

- **Coordinates and dimension.** `E n` is `EuclideanSpace ℝ (Fin n)`.
  The first axis has index zero; `plane x y` is the Euclidean pair in
  source order. An indexed family can have repeated entries, whereas
  `LinearIndepOn ℝ id s` tests a set. Independent finite family sizes
  characterize both finite dimension and infinite dimension; `finrank`
  alone would give zero in the latter case. `degreeLT ℝ (n+1)` includes
  degree `n`. Monomials are indexed starting at zero.
- **Spaces of functions.** `Curves` bundles continuous real functions on
  the subtype `[0,1]`. `Functions` uses the first volume's `area` and
  `stretch`, hence its Riemann integral, not an unrelated integral on a
  different domain. It uses `Chapter07.Parameters.kernelMap` with swapped
  kernel arguments so integration is in the first variable. Its
  continuity and integral linearity come from Volume I, Chapter 7 and
  Chapter 5 respectively. `IsPreconnected` allows the empty set.
- **Norms.** Algebraic linear maps can be unbounded; `ExtendedOperatorNorm`
  takes the supremum in `ℝ≥0∞` (zero on an empty sphere). The ratio formula
  uses only nonzero inputs. `UnitSupremumBridge` identifies the finite
  value on continuous maps with their operator norm. Ordinary finite
  functions use the maximum norm only where intended; `Taxi n` is `PiLp 1`.
  Distinct normed copies of one vector space are compared through a linear
  equivalence and transported bases. The closed convex body's norm uses
  `gauge`; an open unit ball is a strict sublevel.
- **Matrices.** `Mat m n` has `m` rows and `n` columns; `op` acts from
  `E n` to `E m`. The bounds on the sum of squared entries compare the
  Euclidean array norm with the operator norm. The matrix coordinate
  equivalence uses the entry topology. Determinants are signed, including
  in dimension one; absolute values enter volume change. A transvection
  in position `(k,j)` adds row `j` to row `k` with the indicated multiplier.
  Spectra are complex, with the Euclidean complex operator norm. Existence
  of a spectral point and a nearest singular perturbation use positive
  dimension. Positive powers use `k + 1`.
- **Derivatives.** A function on an open set is represented by an ambient
  map with pointwise or `On` hypotheses. `HasFDerivAt` requires a single
  continuous linear map for all increments. `HasPartial` uses
  `HasLineDerivAt` in one coordinate direction. The selectors `part`,
  `Gradient`, `Jacobian` and `Mixed` do not constitute existence proofs.
  In §8.4 the staircase estimate derives total differentiability from
  existing, continuous partials; separately, the entrywise continuity
  criterion assumes total differentiability. The direct increment exercises
  8.3.3–4 use remainder estimates, not formal differentiation of the answers.
  Totalized real division gives the specified zero branches of several
  examples; the derivative at a singular point is justified separately.
- **Charts.** `BijOn`, `MapsTo`, `LeftInvOn` and `RightInvOn` scope inverse
  identities to the chosen neighborhoods. An invertible derivative is
  represented by a continuous linear equivalence. The split domain of the
  implicit function theorem uses a product for Mathlib's block calculus:
  `SplitCoordinates` transports the `WithLp 2` pair to the product and
  `JointEuclideanNorm` gives the squared length. This is a continuous
  linear identification, not an assertion that the maximum and Euclidean
  norms agree. The slit annulus uses `ℂ` as the real Euclidean plane.
  Polar coordinates admit signed radii; the principal sector uses a
  positive radius and `[0,2π)`. The function descended through the polar
  map is required to be smooth only off the origin.
- **Higher derivatives.** `Mixed f i j` differentiates in `j` first.
  `IteratedPartial` lists the indices in execution order, with permutations
  modeled by `List.Perm`. `CoordinateSmooth` requires existence at every
  stage, with continuous functions at order zero. `SmoothnessBridge`
  compares it with `ContDiffOn` on open sets. Four-corner differences use
  nonzero side lengths and real punctured limits. The Hessian argument
  normalizes by an invertible linear change, controls the error uniformly
  over directions and pulls back the strict minimum. Its relative error
  bound is strict only away from the center.

An open record has null declaration and alias. A counterexample and a
corrected statement, when present, have separate source IDs and are linked
in `coverage/issues.json`. The Jacobian conjecture is recorded as a
proposition to be decided, not asserted as a theorem.

## Chapter 9

- **Integrals with parameters.** `SliceIntegral a b F y` uses Volume I's
  oriented Riemann `area` on the first variable. The closed rectangle
  theorem uses joint continuity and a continuous relative partial, not
  just integrability of each section. At the two parameter endpoints
  derivatives are taken within the interval. On an open rectangle the
  function and its partial have a common finite bound; `trim` assigns
  zero to missing endpoints. The draft establishes Riemann integrability
  and the comparison with the restricted measure before using dominated
  differentiation. Convolution uses the two-ended improper limit `Whole`.
  The power quotient is filled by zero at the left edge and the exponent
  at the right. Its partial is used only on positive exponent strips.
- **Curves and clocks.** `Velocity` comprises relative derivatives and
  their continuity. `Regular` requires a positive interval and nonzero
  velocities at both endpoints too. `Pieces` uses a finite set of cuts;
  every positive closed subinterval without an interior cut must be
  regular. `MinimalPathCuts` removes differentiable joins. `Trace` is the
  image, whereas `SimplePath` tests injectivity, allowing a closed path to
  repeat its first point at the end. `SmoothChange` and `Change` are
  bijections of whole closed intervals, not just surjections onto a trace.
  On simple arcs, a nonstationary coordinate recovers the derivative of
  the inverse clock. A closed trace with a different basepoint must first
  be cut and rejoined.
- **Work and length.** `Work` integrates coefficient–velocity pairings.
  `Along` integrates a scalar times speed and `length` takes scalar one.
  The total derivative used in the pullback is compared with the
  continuous relative velocity on each piece via equality on its
  interior. The endpoint values do not change the Riemann integral.
  Additivity permits refinement at arbitrary cuts. Only `Work` changes
  sign on reversal. `HasCurveLength` refers to a simple presentation;
  a general parametrized integral retains traversal multiplicity.
- **Stops and winding.** The oscillatory example indexes reciprocal
  half-periods by `n + 1`; the zero parameter is separate. A `Corner` is
  a nonzero axial point with the trace locally confined to a quadrant,
  forcing both components of a differentiable interior traversal to have
  zero derivative. At the origin a separate argument uses the level
  curves `x² + D y = D²` for small positive `D`: a nonzero relative
  derivative would confine a short traversal to a cone that misses
  some of these levels on the trace. Winding is the signed integer
  determined by angular work divided by `2π`. A parameter visit is a
  member of the preimage of the cut in the closed parameter interval,
  not just an image point.
- **Ordered cover.** For Exercise 9.3.7, Hint 2 (p. 89, lines 28–29),
  `BallChain V A D B` builds a finite sequence recursively. Its two ends
  are `A` and `B`, and `D` is the union of its interior balls. A link
  records an intersection. A splice identifies one common ball and
  separates all sets strictly before it from all sets strictly after it.
  `OrderedBallCover` gives the end balls explicitly. Every ball lies in
  `V`, so the star-shaped potential theorem applies on each one.
- **Primitives.** `Trip` records endpoints and work. `Joined` permits the
  empty trip at equal endpoints. `EndpointWork` selects a cost; its value
  has meaning under path independence and reachability. `ClosedForm`
  requires C¹ coefficients with symmetric cross partials. The radial
  primitive on a star domain has a C² conclusion. For a continuous loop
  contraction the grid proof uses chord work inside local potential balls,
  not derivatives of the homotopy. For a simple arc the local potentials
  are normalized by accumulated work before gluing. Vector fields are
  continuous Euclidean-valued maps, with dot-product work identified
  with the corresponding coefficient integral.

## Chapter 10

- **Coordinates and cuts.** `X ι` is a finite family of real coordinates.
  `Fin n` starts at zero; a sum of two index types places the first block
  before the second. Ordered boxes use coordinatewise order. The product
  norm is the maximum norm; `WithLp.toLp 2` supplies Euclidean lengths in
  the diagonal estimates. Scaling and small-ball lemmas are stated for
  finite-dimensional normed spaces with Haar measure. The outer-volume
  identification uses a nonempty axis type (positive dimension).
- **Darboux integral.** `Grid` records the finite set of axis cuts, with
  the ends supplied by the box. `Block` chooses a closed side of each cut.
  Empty blocks have zero weight; shared walls are null, but both extrema
  see their values. `Riemann` requires compactness, a bound and agreement
  of the two Darboux envelopes. Its extension to compact subsets uses
  intersections with the same blocks. `RInt` selects the lower value.
  The declaration `p091_l07` in `Intervals.lean`
  compares the ranges of sums with Volume I's interval partitions.
  `Criterion.lean` uses the gap estimate in one direction and shrinking
  rational cuts in the other. `integrable` and `bridge` supply existence
  and the value of a set integral **after** proper Riemann integrability.
- **Products.** `Joint` uses product-grid approximations. `p104_l29`
  identifies these with the ordinary combined grid by splitting codes.
  A section need not be integrable: `iterate` permits a choice between
  its lower and upper integrals. `allOrders` quantifies over successive
  choices of deleted coordinates. The improper values in 10.2.6 cut
  off only the outer variable, keeping each inner integral proper.
- **Nullity and oscillation.** `Outer` uses sequences of open rectangles
  and extended sums, not a measurability assumption. `outerVolume`
  compares that infimum with Haar outer volume via small open cube covers.
  `Null` is its zero level. `Spread` uses extended diameter to allow
  infinity; `Osc` takes the infimum over positive radii in the relative
  domain. The Cantor stages start at stage zero; digit index zero has
  weight `1/b` in base `b`. `StairIndependent` handles the choice of
  ternary name before the function is used on real arguments.
- **Regions.** Relative support intersects the ambient closure with the
  original domain. `Boxed` supplies an integrating box for `Whole`.
  `Jordan` tests the indicator; `OnRegion` tests the extension of the
  integrand by zero, with `Jordan` imposed separately where needed.
  `RegionInt` and `Content` use `Whole`. Box independence and
  `regionBridge` justify later changes of domain. On open strips, graph
  endpoints are filled with zero. `SlabDarbouxEnvelopes` works with a
  finite-dimensional base and one varying coordinate.
- **Orientation.** `Loop` uses Chapter 9 paths and `Work`. A positive
  loop has inward left offsets wherever the interior derivative exists.
  `TypeI`, `TypeII` and `TypeIII` express the graph descriptions alone;
  `PiecewiseDomain` carries the topological and path hypotheses.
  `profilesOfTypeIII` restricts the interval in each strip description
  to the actual open projection. On a longer interval the two functions
  could cross outside the projection, giving empty sections and spurious
  signed integrals. `p129_l60` identifies `GraphCirculation` for any such
  profiles with work on every supplied positive boundary.
  For Theorem 10.6.4, `Contours.oriented` identifies the indices of the
  supplied paths with the positive cycle of the domain. Each path
  retains its own interval and multiplicity. `RealCoordinates.work`
  compares the Riemann pullback with the interval integral using
  the bridge in Volume I. The chart preserves area and carries the
  two coordinate directions to the real and imaginary units. The
  integral of curl is proper by continuity and compactness, so
  `regionBridge` applies after the cycle calculation.
  The subdivision counterexample uses the strip between
  `−2x³(1−x)` and `x³(1−x)sin(1/x)` on `0 < x < 1`. Both graphs
  close up at the endpoints with continuous nonvanishing vector
  velocities. The disproof even allows overlapping pieces contained
  in the closure of the domain and coverage by their closures.
  Discs use real pairs or complex coordinates; `HarmonicPlane` uses
  `HarmonicOnNhd`. `ProperCircularMean` records the angular Darboux
  integral, separate from the normalized circle average.
- **Jacobian.** `Jac` is signed; volume transport uses its absolute
  value. The compact rule proves proper integrability of both pullbacks
  before the measure integral identity is used. The support variant
  in 10.7.5 sets the weight to zero off the specified neighborhood.
  For 10.7.6 the bounded-weighted-product correction and the improper
  limit along compact Jordan exhaustions are distinct results.

## Chapter 11

- **Complex values and limits.** `ℂ` has the usual field operations,
  Euclidean norm and conjugation. Real-variable velocities use relative
  derivatives at endpoints. `CRI` and `CArea` use the two Volume I
  Darboux integrals; `ProperComplexIntegral` uses Chapter 10's one-axis
  bridge to relate them to interval integrals. `OrderedSum` and `prefix`
  use `Finset.range` limits so no rearrangement is implicit. Positive
  frequencies in one-sided series start at `n+1` when indexed by `ℕ`.
  `UniformSize` is extended-valued for unrestricted functions; on
  compact domains continuous maps use the ordinary sup norm.
- **Analyticity.** `PowerTerm` uses the displacement from the center.
  `Radius` is the extended nonnegative radius of the scalar multilinear
  series. Interior convergence and the exterior term obstruction leave
  the boundary undecided. `AnalyticOnNhd` is taken over the domain
  scalar field, including real expansions with complex coefficients.
  A flat smooth germ and a smooth jet of radius zero are different
  obstructions. `RationalPresentation` keeps the original denominator:
  cancellation may give a removable value without adding it to the
  original domain. Escape at infinity uses the cobounded filter.
- **Families and paths.** `CommonBound` has one bound for the entire
  family, whereas `BoundedAtEachPoint` allows dependence on the point.
  `CommonContinuity` uses one modulus. `CompactOnBall` takes the
  closure of the image of the open unit ball. For 11.6.6, the compact
  parameter and integration spaces can be the closed disk and circle.
  The circle is included in the Euclidean plane, the parameter map is
  extended continuously outside the unit interval, and Chapter 9's
  piecewise path supplies the speed for the pushed-forward measure.
  The Peano construction uses `n+1` mesh intervals, then rescales and
  reverses time to cover both sides of the initial point.
- **Approximation.** The even polynomial kernel is normalized on the
  symmetric unit interval. `WeightedAverage` uses the padded remainder
  after subtracting a chord. `AlgebraLaws` does not assume a constant
  function or even a member. `FamilyAlgebra` packages a nonempty family
  as a multiplicatively closed submodule of continuous maps. Multipliers
  give a unital auxiliary algebra without assuming the original one
  contains one. Finite interpolation uses the set of distinct nodes and
  corrects each approximant by the Lagrange interpolant of its errors.
  `DerivativeChain` requires continuity through the endpoints at every
  order. `UniformJet` gives one polynomial sequence for all orders,
  and summing `jetError` over those orders gives convergence in the
  stated norm.
- **Fourier analysis.** `Turn` is `2π`; `Torus` is its additive quotient.
  The signed modes use the positive exponential for synthesis and the
  negative one for analysis. `SymmetricSum` includes both endpoints
  and zero. `AngularData` records the period, interval integrability
  and a bound, all supplied by a proper periodic function. The general
  pairing is linear in the first entry, so Hilbert-space arguments are
  reversed. `MeanSquareSize` uses length measure; `PeriodL2` uses
  probability Haar measure. `ProperPeriodParseval` transfers the mixed
  pairing and error limit back to angular integrals. The delta notation
  describes action on test functions, not pointwise convergence to a
  density. The dyadic sine amplitudes are split between opposite modes.
