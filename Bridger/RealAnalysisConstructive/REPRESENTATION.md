# Mathematical conventions

The root imports are `Bridger.lean` and `Bridger/RealAnalysisConstructive.lean`.
Files in the manifest are relative to this directory. Chapter 0 uses namespace
`Bridger.RealAnalysisConstructive.Chapter00`. Labels of the form `p021_l44`
refer to one-based PDF pages and extraction lines, not printed labels.
Each PascalCase alias names its source declaration directly.

## Chapter 0

- The introduction's interval families use closed rational endpoint pairs.
  Self-intersection excludes reversed endpoints. The overlap proof uses the
  maximum of the two lower endpoints; precision can be supplied by a selector.
  These are preview conditions, not an identification of families with `ℝ`.
- For the introduction's analytic statements, `ℝ` is an external model.
  The bound uses half a supplied unit-tolerance radius. Half-radius samples
  produce compatible intervals independently of the classical `Dense.extend`
  bridge, which also satisfies the enclosures. Finite punctures use a
  nondegenerate closed interval so the remainder is dense. Bounded change uses
  a supplied uniform first-order remainder radius and a finite mesh, not a
  pointwise mean-value witness. The quotient excludes equal arguments.
- `ℕ` starts at zero. `Finset.range n` indexes the odd terms `2*i+1` and
  positive squares `(i+1)^2`. The induction principles are stated for sets.
  `Difference` represents integer differences of naturals. `same` balances
  sums without subtraction. The primary project laws use natural arithmetic
  before relating this representation to `ℤ`.
- `Fraction` keeps signed integer denominators with nonzero evidence, even
  for unreduced pairs. `same` is cross-product equality, not structural
  equality. `val` relates it to `ℚ`; `present` goes back. The comparison
  algorithm accounts for denominator signs, then compares signed integers.
  Its cost counts three-way digit comparisons, not arithmetic or bit operations.
  Repeated midpoints give explicit interior points and exact dyadic gaps.
- The triangle inequality for fractions scales by the absolute denominator
  product and uses the integer result. Power inequalities are stated for
  ordered rings where possible, with positive integer exponents indexed by
  positive naturals. Bernoulli's ordinary one-step proof uses `x ≥ -1`;
  the wider range uses Mathlib's two-step argument.
- Polynomial divisibility uses a recursive quotient in a commutative ring
  and two indeterminates over `ℤ`. `Nat.fib` agrees at indices 1 and 2;
  index 0 is auxiliary in the prefix induction. Escape uses a norm so the
  estimate applies to complex sequences. Consecutive products include
  arbitrary signed starting values and the empty product. The last figure
  uses inclusive finite index ranges starting at one.

## Chapter 1

`Bridger.RealAnalysisConstructive.Chapter01` uses the following conventions.

- `Q` is `NonemptyInterval ℚ`. Its order is inclusion, whereas `sep I J`
  means that the right endpoint of `I` is strictly below the left endpoint
  of `J`. Thus touching closed intervals meet. `times` uses the hull of all
  four corner products. Products of families use independent choices of
  factors, even for a repeated family.
- `Fam` is a set of rational intervals. `consistent` means pairwise
  intersection, `compatible` means cross-intersection, and `fine` asks for
  width strictly below each supplied positive rational tolerance. `Number`
  retains the family and proofs of fineness and consistency. Its setoid
  equality `≈` is compatibility, not structural equality. `embed` uses a
  singleton, and `maximal` saturates a presentation without changing its value.
- Strict order has a separating interval pair as witness. Weak order denies
  separation in the other direction. `apart` is a strict sign disjunction;
  inverses and quotients require this witness and use only separated input
  intervals. No linear-order instance for `Number` chooses an exact sign.
  The epsilon alternatives use rational comparisons, and approximate finite
  extrema use rational samples. Existence proofs in `Prop` express witness
  guarantees, not an executable selector for an arbitrary set of intervals.
- `halves` bisects a rational bracket. `rootBox` starts at index zero with
  the sorted pair for 1 and the radicand; the next lower endpoint is the
  radicand divided by the average. For the alternating sums, term `i` in a
  `Finset.range` represents term `i+1` in the text. Panel `n` has the even
  and following odd partial sums as endpoints.
- `val` in `Interpretation` is an external real model using the supremum of
  the lower endpoints. Each member supplies an upper bound and shows
  nonemptiness. The comparison, equality and operation lemmas justify
  transferring algebraic identities and identifying analytic constants.
  The model's classical weak disjunction is not a uniform constructive
  procedure for selecting a weak sign.
- `RBox` has ordered `Number` endpoints; `liftQ` changes the membership
  domain from rational points to real presentations. `limitBoxes` takes
  **all** rational overspreads of members, not a single rounded choice.
  The thirds construction supplies fineness, and endpoint comparisons
  supply consistency and the common point. Uniqueness is up to `≈`.
  Arithmetic of limiting families transfers fineness via rational
  overspreads of the real operations. The denominator must be a unit.
- In the appendix `P : ℕ → Bool` supplies the signs; only positive indices
  enter the sum. `goldBox P n` centers at the sum through `N = n+1` with
  radius `2^(1−N)`. A later prime gives a zero digit by doubling that prime,
  so even arbitrary signs cannot cancel a first nonzero digit. `alarm m`
  tests all positive inputs through `m`. The appendix distinguishes this
  bounded test and the epsilon alternatives from exact trichotomy.

## Chapter 2

`Bridger.RealAnalysisConstructive.Chapter02` separates interval procedures
from their interpretation on `ℝ`.

- `Rule` acts on Chapter 1 presentations with domain evidence and preserves
  compatibility. A real map on a restricted domain is represented by a total
  map used only with membership hypotheses. `SectionOn` requires the right
  inverse to land in the input interval. `Mutual` also types the forward map
  and requires the other composite. `Set.SurjOn` expresses coverage alone:
  the tent example hits every required level but also overshoots. For
  composition the intermediate values must lie where the outer bounds hold.
- `Lower` and `Upper` compare **signed** increments on ordered pairs.
  `Bi` carries the positive ordered constants. A decreasing map has two
  negative constants instead. Its inverse uses the entire reversed image
  interval, not only the repeated endpoint on PDF 96. The stray negative
  range on PDF 97 is not part of the one-sided conclusion.
- A `Panel` is an endpoint pair; `Coherent` compares every left end with
  every right end, including its own. `complete` uses all rational overspreads.
  A `Chain` starts at index zero. Ordinary cuts use two rational samples,
  with total width below the lower slope times a quarter-length. A strict
  separation chooses an adjacent half, overlap the middle half. The input
  widths already give fineness; the upper slope bounds **image** errors.
  The initial upper image on PDF 86 is read as the function at the right end.
- Singular cuts carry a `Mark` through the iteration: the next panel is on a
  known side, touches zero, or still straddles it. The negative-quarter
  tolerance uses a positive distance. Away from zero the output cutoffs
  divided by the global upper slope supply input cutoffs. Positive local
  slopes and sign preservation give the single-chain result. The separate
  external construction `p097_l18` joins half-domain sections by target sign.
  Choice assembles the witness guarantees in `Prop`; this is not an executable
  selector for arbitrary sets or a claim of decidable order on presentations.
- Positive powers use a positive natural root index. The signed odd root
  is the difference of roots of the two positive parts. The rational power
  uses a signed numerator and a positive denominator; `p101_l22_witness`
  constructs its presentation by inversion. `familyExp` sorts the two
  rational endpoint powers. Cross-order and a width budget with divisor
  increased by one establish completion independently of `expValue`.
  `expSample` intersects a sampled bracket with a fixed one in the saturation.
  Raw presentations also work after the first width restriction. The
  real-argument slope proof extends the rational estimate by closedness;
  the ledger separately addresses sign errors in the printed interval proof.
- Increasing and decreasing exponential inversions use different endpoint
  orders. Integer brackets allow a negative index for a base below one.
  `Real.logb` is identified with the constructed section on the selected
  image. The improved natural-log bounds use secants, not the calculus
  exercise or the motivating derivative. The completed secant construction
  extends to positive bases by reflection below one and a singleton value
  at one. Normalization precedes the bridges to `Real.log` and `Real.exp`.
- For the two versions of log two, every alternating panel is compared with
  every secant panel; one overlapping pair is only evidence. Decimal precision
  in the near-integer example means absolute error below half a last-place
  unit. The script brackets π by outward-rounded radical iterates and
  evaluates the exponential at one sixty-fourth of the argument before
  raising the result to the sixty-fourth power.

## Chapter 3

The namespace is `Bridger.RealAnalysisConstructive.Chapter03`.

- `SeqR` starts at zero. `Lim` is the filter limit, `Mod` uses weak error,
  `Strong` uses strict error, and `PairMod` requires positive thresholds.
  The filter bridges allow a change of precision; transfer from a Cauchy
  modulus to the limit keeps the **same** threshold. The reciprocal-radius
  panels construct a Chapter 1 `Number` via Chapter 2 overspreads. Conversely,
  selecting boxes narrower than `1/(n+1)` yields two endpoint sequences
  converging to the family value.
- `QSeq` retains rational terms. Equality means null difference, not
  equality of functions. Strict order uses separate indices and rational
  margins. The diagonal samples row `n` at its own `1/(n+1)` threshold.
  Choice packages existential moduli and limits; it does not make arbitrary
  real comparisons executable. Division at a unit limit uses a nonzero tail.
- `At` uses a deleted neighborhood. Reflected arguments cover the negative
  end of the line. Explicit Euler brackets, logarithmic growth cutoffs and
  root estimates complement the asymptotic statements. The zero index in a
  positive-index limit is immaterial; in a sum it is not discarded.
- `pref s n` counts `n` terms. The inclusive partial sum with subscript `n`
  is `pref s (n+1)`. Positive-index series use successor terms, for example
  `harm i = 1/(i+1)`. `Conv` uses ordered prefixes, `Escapes` requires a
  specific infinity, and oscillation may satisfy neither. `Absolute` uses
  ordered magnitudes; `absolute_iff` bridges it to `Summable` over the reals.
  Conditional series do not use unordered summation.
- The geometric error bound starts at the first omitted index. On positive
  terms `ratioBounds` justifies multiplication in place of division; the
  multiplicative form also handles zero terms. The alternating arguments
  use both affine interpolation and a separate parity induction. The log
  two and π/4 proofs use eventual membership in each original rational panel.
- Rearrangements are permutations of indices. `coverIndex` takes the largest
  inverse position plus one, or zero for the empty set. Error budgets use
  absolute tails, including outside finite product rectangles. The greedy
  rational construction takes the least unused nonnegative term at or below
  the target and a negative term otherwise. This assigns zeros to one side;
  repeated crossings give exhaustion, and the next-term size controls
  overshoot. The witness is mathematical, not a compiled program.

## Chapter 4

The namespace is `Bridger.RealAnalysisConstructive.Chapter04`.

- `Radius f S e d` keeps the positive input radius, strict distance test and
  weak output bound. `UC` quantifies over positive tolerances; `Scale` takes
  an actual radius function. Halving a tolerance gives the strict metric
  bridge. Composition uses the inner function's domain and strict control
  at the outer radius. The product uses two bounds and a reciprocal needs
  positive separation. Total division, logarithms and real powers in `ℝ`
  do not enlarge the intended domains.
- Finite meshes use nodes 0 through `n`. A separated comparison and
  approximate finite extrema give sample points, not a selector for exact
  maxima. Nonnegative roots and signed odd roots use Chapter 2. The
  negative-input convention for `Real.rpow` is an external comparison;
  the absolute-base alternative is identified separately.
- Image Cauchy thresholds use the input threshold at half the supplied
  radius. The limit is represented by a Chapter 1 `Number`. Relative,
  deleted and one-sided limits use distinct filters. `DenseIn` tests open
  intervals, and `Punctured` requires positive distance to each listed
  point. For the extension, `boxesAt` collects all allowed real panels;
  `complete` takes their rational overspreads. The common point agrees with
  the original map and retains **every** original radius. The sequence
  construction is separate. Uniqueness is `EqOn` on the target, not on
  arbitrary values outside it. Choice packages existential witnesses.
- Union tags, `SignAt`, `JumpBranch` and `Known` are data. Existence after
  erasure or a classical total comparison does not give a branch algorithm.
  `splice` uses two clamped evaluations and the shared value. The polygonal
  interpolant uses increasing adjacent nodes, not the empty reversed pair.
  The five subinterval conditions are the source's `C1` through `C5`.
- The Riemann example evaluates a supplied rational by its reduced positive
  denominator, or returns zero from strong irrationality. At a classified
  center the finite candidate argument uses rational comparisons or the
  supplied strict gaps. `riemann` is only the external total comparison.
  The integral, ordinary derivative and pointwise-limit comparisons in
  Appendix I are not claims about all constructive functions.
- The singular inverse uses Chapter 2's marked brackets, two outer inverse
  bounds and a central gap. A signed upper slope alone allows a downward
  jump. The corrected two-sided version assumes sign preservation and
  positive local lower slopes. The one-sided endpoint construction proves
  that the limiting argument maps to zero without prescribing that argument.
- Appendix III reuses the signed digits at positive indices. The rational
  evaluator `p181_l03` takes a sum through `n+1` and uses two positive parts,
  not an exact sign of the limiting sum. For rational error `e > 0`, use
  `n+1 > 2/e` and the left endpoint of an input box of width below `e/24`.
  A finite alarm permits a bounded digit scan; the first nonzero digit gives
  the sign and hence the outer zero. Splitting on the real order from a bare
  negation of the conjecture is a separate external comparison. Exact sign
  information at the midpoint and the weaker information from a supplied
  zero are separate reductions.

## Chapter 5

The namespace is `Bridger.RealAnalysisConstructive.Chapter05`.

- A partition has nodes `0,…,n` with repetitions permitted. Term `i`
  uses the closed cell from node `i` to node `i+1`, so a sum over
  `Finset.range n` matches the book's terms `1,…,n`. `Strip` records the
  two rectangle sums together. `p184_l28` converts in both directions;
  the comparison by total cell count allows an empty remainder at a
  repeated endpoint. Each side keeps its own widths.
- `IntegralNumber` applies the rational overspread completion of Chapter 2
  to this coherent, fine family. `area` uses the minimum endpoint for
  orientation. Its total helper `direct` returns zero outside the fine
  case; this is **not** an existence convention. For an ordered uniform
  segment `p185_l78` gives the value of the presentation. Monotone data
  give a separate fineness argument without assuming continuity.
- With a Chapter 4 scale `D`, use `α = ε/(2(b−a+1))` and one plus the
  floor of `(b−a)/D(α)` cells. `leftApprox` and `p187_l18` give a
  specific tagged approximation with strict error below ε. Arbitrary
  admissible tags have the stated weak bound. These are mathematical
  witness guarantees over the real model, not a claim that exact order,
  choice or floor on real inputs is executable.
- `areaEq` derives agreement with `intervalIntegral` on continuous compact
  segments by checking both laws and using uniqueness. External integration,
  differentiation and summability facts enter through such comparisons,
  not as the definition of the completed integral. In the average exercise
  use the value at the point when the interval has length zero.
- `LocalUC` concerns all closed subsegments. The strict cutoff predicates
  restrict to the indicated domain; filter limits `Upper`, `Lower`, `Ends`
  and `Starts` describe values, with local regularity supplied separately.
  `CutoffPanels` completes oscillation-controlled enclosures to a number.
  `Diverges` means escape to an infinity. `Whole`, `InteriorSingularity`
  and `OpenRay` require both limits independently, not principal values.
  Gamma and Laplace are value relations. Gamma uses a positive parameter;
  the Laplace guarantee requires regularity near zero as well as tail control.
- The integral test is stated with the book's full real domain and
  separately on the nonnegative ray. `p198_l63` compares the strict
  finite-block criterion in Chapter 3 with the cutoff criterion here.
- `RiemannValue` records a partition and the sum of its proper or
  improper cell values. The series variants use ordered prefix limits,
  with `𝓝 b` for a finite bound or `atTop`/`atBot` for an infinite one.
  For piecewise uniform data use adjacent intervals with disjoint interiors.
  Clip both requested endpoints to each piece, integrate its own closed
  extension and add the oriented values. On a strict partition the sum
  is independent of the closed extensions chosen, and for the entire
  segment no clipping is needed. The Jump formulas agree with
  Chapter 4's branch data on the interiors; no choice of a shared value
  at a jump is needed for the primitive.

## Chapter 6

- `UD f F S` retains the specified derivative and one positive radius for
  every error budget. `DR` uses a strict input radius, a weak output
  bound and distinct inputs in the domain. `Small` leaves the diagonal
  free. The increment, secant and factored remainder forms are related
  before using them. Uniqueness requires arbitrarily close distinct
  samples; it is not built into the definition.
- `withinD` is the comparison with a Mathlib derivative relative to the
  domain. `smoothD` and `compactD` are classical transfers, using a
  mean-value argument and, on compact segments, uniform continuity.
  They do not identify mere pointwise differentiability with `UD`.
  The bounded-change proof uses Chapter 0's mesh and `exercise_6_1_10`
  transfers an actual derivative-continuity radius back to the secants.
  Inversion uses Chapter 2's interval construction and positive lower
  slope. Gluing and extension keep both functions and derivatives.
- `area` and its Chapter 5 comparison with `intervalIntegral` supply
  the integral values. The first fundamental theorem keeps the original
  continuity radius, and the second allows oriented endpoints. A
  separate fine-chain argument needs only short partitions within the
  set. The oscillatory signed-domain power comparison uses Chapter 4's
  total real power. For the rough primitive example a uniformly summable
  cosine series has two candidate shifts per level; both freeze all
  higher terms, and one forces an unbounded sequence of secant slopes.
- Strict extrema use punctured neighborhoods. The two quotient derivative
  formulas refer to removable fillings, not to division by zero. In
  Hölder normalization use the powers `p,q` for the masses and their
  reciprocals for the two weights. The zero-length case needs no
  vanishing-integrand inference. The final integral comparison uses
  Mathlib's nonnegative Hölder inequality after the compact bridge.
- `Joint` requires a common radius in both coordinates; `PartialD` starts
  with uniform differentiation for each fixed integration input. Joint
  control of the partial supplies the common radius. `CommonLimit` keeps
  the cutoff independent of the parameter, including on a half-open
  interval. A bound for partial derivatives does not imply convergence
  of the function integrals. For decreasing integrators with jumps the
  comparison uses Mathlib interval integrals and right-tag Stieltjes
  sums with an explicit mesh-times-variation error. On differentiable
  inputs the result returns to `area`; a second proof uses parts.
- The gamma recursion passes the finite parts formula to reciprocal and
  increasing cutoffs. The negative strips use recurrence, not a convergent
  integral at zero. The compact derivative comparison uses an integrable
  logarithmic envelope. Laplace regularity is on compact parameter
  intervals above the growth bound; the power row requires exponent
  greater than −1. In the independent project `ilog` integrates the
  reciprocal and `iexp` inverts it. Signed rational values are integer
  powers of positive roots of the new base, and density gives agreement
  of uniform extensions. No old exponential or logarithm law is assumed
  for these functions.
- The sine integral uses the filled `Real.sinc`; finite rectangle
  integration bounds its difference from arctangent by `3/M`. The last
  problem uses value zero at zero and `−π` at one on the nonnegative
  ray, with separate signed convergence and absolute divergence proofs.

Lean was not run and the proofs remain unverified.

## Chapter 7

- A row family `FS` has whole-number indices. Statements restrict inputs
  to their stated sets. `PW` uses Chapter 3 column limits; `U` uses one
  error cutoff for all inputs. `uniform_iff` and `rate_iff` relate the
  weak-error definition to `TendstoUniformlyOn` and to a threshold
  function. `p241_l28` builds interval-number witnesses from a shared
  pair modulus, increasing the strict cutoff by one. For monotone rows
  a finite mesh with clamped left and right probes gives a common index.
  The iterated factorial cosine test is a classical comparison with a
  rationality indicator, not an algorithm deciding rationality.
- `sums u n` takes the first `n` terms, so the inclusive prefix is at
  `n+1`. `US` concerns the existence of a uniform limit of those ordered
  prefixes. An index shift preserves uniformity; absolute convergence
  uses `mags` or Chapter 3's `Absolute`. Signed endpoint statements
  retain `SumTo` even when no unordered sum exists. Abel bounds start
  the partial sums afresh at the left edge of each block.
- Integration uses Chapter 5's oriented `area` and explicit tail
  cutoffs. The derivative interchange theorem uses Chapter 6's `UD`
  and a value at a single anchor. The rotated staircase has `n+1`
  cells; its two open half-cells have slopes of opposite sign but the
  same speed. Filling in corner speeds does not turn uniform convergence
  of heights into convergence of the length integrals.
- `Inside` is interior convergence, `Rep` specifies values and `Rad`
  is a greatest positive radius. The zero-radius and entire cases are
  separate. Reciprocals use a triangular recursion and an explicit
  smaller radius. The elementary Tauber estimate uses `1−1/n`; for
  the one-sided variant, polynomial upper and lower approximations in
  `exp(−k/n)` have nonnegative signed errors. The transition window
  has at most `2δn+1` indices; the other errors have a geometric bound.
- Taylor coefficients use jets at the chosen center. `JetD` records
  derivative agreement within the interval, including at its endpoints.
  The integral remainder uses a tower of uniform derivatives; the
  moving center gives a telescoping derivative. Signed bounds use an
  unordered interval, while the magnitude estimate uses the larger
  absolute endpoint. Smoothness does not assert equality to the series.
- Sine and cosine are identified by ordered factorial expansions.
  Alternating panels and the Chapter 6 inverse construction locate
  the first crossing; comparison with `Real.pi` identifies the quarter
  turn. Least periods are positive. Tangent is restricted to nonzero
  cosine, and the inverse uses the principal branch.
- Raabe comparison needs only eventual positivity. Two series realize
  opposite outcomes at test value one. For binomial exponent `p`, the
  right endpoint diverges for `p ≤ −1`, converges conditionally for
  `−1 < p < 0` and absolutely for `p ≥ 0`. The left endpoint diverges
  for every negative exponent. For nonnegative exponents a common
  magnitude majorant works on the closed unit interval.

## Chapter 8

- A complex presentation is a pair of Chapter 1 `Number`s. `evalZ`
  compares coordinate agreement with equality in `ℂ`. The inverse
  uses strict positivity of the sum of squares as apartness evidence,
  not a test deciding whether an arbitrary coordinate is zero.
  Rational rectangles split the precision budget between coordinates.
  `CUC` and `CUD` use strict input radii, weak output bounds and, for
  difference quotients, distinct arguments. Their component criteria
  use the Chapter 4 and 6 moduli.
- `orderedZ` means convergence of consecutive finite prefixes, not
  unconditional summability. Absolute convergence is separate. On
  a disk of radius `R` the exponential remainder after `n` terms is
  bounded by `2Rⁿ/n!` once `2R ≤ n+1`. The geometric comparison uses
  a radius strictly inside the convergence disk. Powers of a phase
  have integer exponents unless a logarithm branch is specified.
- `trigPrefix` includes the raw index zero. The real Fourier prefix
  instead starts with `A f 0/2`; the complex prefix pairs `k` and
  `−k` after its constant. These are formal objects until a convergence
  hypothesis or estimate is given. For half-period `L > 0` the phase
  uses `πt/L`; the real and complex normalizers are `1/L` and `1/(2L)`.
- `definition_8_2_8` and `p297_l03` keep the two Chapter 5 value
  witnesses. For a weight bounded by one with slope bound `M`, a
  tail oscillation below `d` bounds the weighted tail by
  `d(1+M(b−a))`. Applying this on each side of each singularity
  gives sine and cosine certificates. For parity, split into panels
  with at most one improper end, refine at zero and compare values
  via one-sided limits. Reflection exchanges the two limit directions.
- `Regular` is the separate interval-integrable comparison domain.
  `p292_l37` compares every witnessed partition value on this overlap.
  The derivative of a convergent series of windowed cosine packets
  gives a conditional cell outside it. The L¹ Fourier decay theorem
  cannot be used on arbitrary Chapter 5 data. The bracket is linear
  in the first slot and averages over one period; `Pairable` names
  integrability of the relevant products. Energy zero identifies an
  almost-everywhere class, not a chosen pointwise representative.
- `raw` is the rational Poisson kernel; `P` divides it by `2π` for
  convolution against ordinary length. The near/far error bound uses
  mass on **both** outer intervals. Evenness supplies the second
  estimate for `P`. For general kernels a density supported to the
  left shows why the positive tail alone is insufficient.
- `wrap` uses a half-open period, with endpoint matching for continuity.
  The step's `side` takes a strict-cell witness; its zero fill `stair`
  is separate from this partial function. Graphs use functions and
  exact finite prefixes. Midpoint samples at `π/(2N)` give limiting
  height `(2/π)∫₀^π sinc`; alternating polynomial bounds place the
  excess over one strictly between 0.178 and 0.180.
- Classical comparisons are separate: cardinality for unrestricted
  coefficient assignments, uniform boundedness for divergence at
  one point, and Mathlib's whole-line transform at frequency `s/(2π)`.
  Inversion assumes that the function and its transform are integrable
  and that the function is continuous at the reconstruction point.
  None of these comparisons supplies
  a constructive selector or the almost-everywhere convergence theorem.

Lean was not run and the proofs remain unverified.
