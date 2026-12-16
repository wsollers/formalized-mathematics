# Walter Rudin: Principles of Mathematical Analysis

Updated 2026-12-16. Reviewed Chapter 11 through PDF 351, including the bibliography, symbols and index after Exercise 18.
Source review runs through Chapter 11, Exercise 18. The [counterexample to 10.43(b′)](RegularityArgument.md) refutes the printed C² conclusion. The [24 earlier flags](RESOLUTIONS.md) yielded one transcription correction, 18 refutations and five convention issues. Every remaining source entry has a Lean proof or definition. All 19 refuted and five ambiguous originals now have [verified corrected formulations](CORRECTIONS.md).

The supplied PDF is the third edition, SRC-000281, with 351 pages. Identity
matches the actual PDF hash, source manifest and read-only Librarian catalog.
Librarian has no extracted pages for this copy. Existing legacy OCR is cached
outside Git and used only for locators; mathematical statements were checked
against PDF images. See `SOURCE.md` for exact provenance and limitations.

## Coverage at this checkpoint

| Measure | Count/status |
|---|---:|
| PDF pages registered | 351 |
| Fully image-audited pages | 351 (PDF 1–351) |
| Partially audited page | None at this checkpoint |
| Verified source declarations | 2,732 |
| Inventoried disputed source statements | 24 |
| Total inventoried unverified source entries | 24 (19 refuted, 5 ambiguous, 0 pending) |
| Verified corrections (separate from original claims) | 24 / 24 |
| Direct aliases checked | 3,737 |
| Verified supporting declarations counted separately | 1,005 |
| Chapter 11 verified source / supporting declarations | 199 / 77 |
| Chapter 11 disputed originals | 4 |
| Chapter 10 verified source / supporting declarations | 515 / 338 |
| Chapter 10 disputed originals | 2 |
| Chapter 9 verified source / supporting declarations | 297 / 40 |
| Chapter 9 disputed originals | 2 |
| Chapter 8 verified source / supporting declarations | 202 / 99 |
| Chapter 7 verified source / supporting declarations | 140 / 36 |
| Chapter 6 verified source / supporting declarations | 150 / 105 |
| Chapter 5 verified source / supporting declarations | 119 / 25 |
| Chapter 5 disputed printed originals | 2 |
| Chapter 4 verified source / supporting declarations | 158 / 20 |
| Chapter 4 disputed printed implications | 2 |
| Chapter 3 verified source / supporting declarations | 353 / 142 |
| Chapter 3 disputed printed originals | 4 |
| Remaining unreviewed OCR paragraph candidates | 0 |
| Reviewed candidate dispositions | 5,652 |
| Full source inventory complete | Yes |
| Full book formalization complete | No |

The candidate counts are **not mathematical statement totals**. The original
5,652 OCR paragraphs can split, merge, or contain no mathematical item. The
2,732 verified entries include definitions, examples, identities, claims,
theorem parts, field laws, notation, proposition parts, a corollary, and
arithmetic conventions. Supporting lemmas and disputed statements are excluded
from this source-verification count.

Completed mathematics, in book order:

- Example 1.1 and Remark 1.2: no rational square equals two; Rudin's explicit
  rational transformation, its identities, absence of extrema on either side,
  and strict rational midpoint inequalities.
- Definitions 1.3–1.8: sets and inclusion, rational notation, orders, upper and
  lower bounds, supremum/infimum characterizations and supremum uniqueness.
- Examples 1.9, Definition 1.10 and Theorem 1.11: rational sets without
  suprema/infima, attained and unattained bounds, positive integer reciprocals,
  failure of rational order completeness, and greatest lower bounds derived
  from the least-upper-bound property in an arbitrary linear order.
- Definition 1.12 through Proposition 1.18: field structure and laws, arithmetic
  notation, rational field examples, additive/multiplicative cancellation and
  uniqueness, sign identities, ordered-field laws and inequalities.
- Theorems 1.19–1.21: an explicit complete ordered-field witness containing
  the rationals, the archimedean property, rational density, unique positive
  nth roots, the source's power sublevel sets and supremum characterization,
  the difference-of-powers identity, and the multiplicative root corollary.
- Section 1.22: greedy decimal construction, maximality of integer part and
  successive digits, finite digit sums, and the real number as their supremum.
  Arbitrary decimal partial sums are bounded; supporting lemmas prove their
  supremum exists and expose the repeating-nine/canonical-digit distinction.
- Definition 1.23: extended-real order and completeness, suprema/infima of
  unbounded real subsets, failure of field cancellation for the specified
  addition, finite-real arithmetic with infinities, and finite terminology.

- Definitions 1.24–1.27 and Theorems 1.25–1.29: ordered complex pairs,
  coordinate operations, field structure, explicit inverses and positivity of
  their denominators, the real-field embedding, and the imaginary unit.
- Definitions 1.30–1.32 and Theorems 1.31–1.33: conjugation and its identities,
  real and imaginary parts, absolute value as a unique nonnegative square
  root, real absolute-value cases, multiplicativity, real-part bound, and
  triangle inequality. A separate helper identifies this absolute value with
  Mathlib's complex norm.

- Notation 1.34 and Theorem 1.35: finite complex sums and Schwarz's
  inequality. The proof follows the source's zero-sum case and residual-sum
  expansion. The zero-case claim, residual identity, and nonnegativity claim
  have separate reviewed source entries; the pointwise expansion is counted
  separately as a supporting lemma.

- Definition 1.36, Theorem 1.37, and Remarks 1.38: real Euclidean tuples,
  coordinate operations, vector-space structure and laws, the origin, scalar
  product, and square-root norm. All six norm inequalities/properties are
  verified, with Schwarz reduced to 1.35 and the triangle proof following
  the source's squared-norm expansion. The metric uses norm distance; explicit
  equivalences identify the line with the reals and the plane with the complex
  numbers, preserving their norms. Two helpers connect the source formulas to
  Mathlib's inner product and Euclidean norm.

- Chapter 1 appendix, Steps 1–3: actual rational-subset cuts satisfying
  nonemptiness, properness, lower closure, and no greatest member; membership
  consequences; strict inclusion and its total-order properties; and the
  least-upper-bound property, proved by constructing the union cut. These
  proofs do not use completeness of Mathlib's real numbers. Rational lower
  rays and agreement with subtype order are separately counted helpers.
  The cut-field structure is completed in Steps 7–9 below.

- Chapter 1 appendix, Step 4: addition as rational sums, the zero cut,
  commutativity, associativity, and the zero identity. The negative-cut
  construction satisfies all three cut conditions. Both inverse inclusions
  are proved, including the source's Archimedean assertion about consecutive
  integer multiples straddling a cut. Thus all five additive axioms hold for
  the explicitly defined operations; no real-completeness shortcut is used.

- Chapter 1 appendix, Step 5: all four consequences of Proposition 1.14
  for cuts (cancellation, uniqueness of zero and inverse, double negation),
  inclusion preservation, strict-order compatibility, and the equivalence
  between positivity of a cut and negativity of its opposite. Two helpers
  derive the left-zero and left-inverse identities from the established laws.

- Chapter 1 appendix, Step 6: positive-cut carrier, product with the printed
  non-strict bound p≤rs, unit cut, product positivity, and every multiplicative
  axiom M1–M5 and distributivity. Complete proofs fill in the source's omitted
  arguments. The explicit inverse construction and restricted positive addition
  are counted as supporting infrastructure. The continuation now completes multiplication on all cuts and the full ordered-field structure.

- Appendix Steps 7–9: signed multiplication, all field laws, order compatibility,
  rational lower-ray embedding preserving both operations and order, its subfield
  isomorphism, and uniqueness of complete ordered fields.
- Exercises 1–7: irrational translations/scalings, square root of twelve,
  cancellation, bounds, infimum duality, rational and real powers defined by
  suprema, all logarithm-construction estimates, and existence and uniqueness.
- Exercises 8–15: complex fields cannot be ordered, lexicographic order and its
  failure of completeness, explicit complex square roots and exact root count,
  unit-factor decomposition and uniqueness cases, norm inequalities, the unit
  parallelogram calculation, and the full equality criterion in Schwarz.

- Exercises 16–18: all equal-distance locus cases and dimensions, the
  parallelogram identity, and existence of perpendicular vectors with the
  exceptional one-dimensional criterion.
- Exercise 19: center definition, corrected nonnegative-radius locus,
  distinct-center positive-radius result, and equal-center counterexample.
  The original assertion remains inventoried rather than verified.
- Exercise 20: weakened cuts retain total order, least upper bounds and
  additive axioms A1–A4 with the closed zero ray, but fail A5.

Chapter 2, through Exercise 30:

- Functions, equivalence and cardinality, explicit integer enumeration,
  infinite subsets, sequences, countable unions/products, algebraic numbers,
  and the diagonal uncountability argument.
- Metric axioms, Euclidean and subspace metrics, intervals, cells and balls,
  convexity, all ten topological definitions, open neighborhoods, and the
  infinitude of neighborhoods of limit points.
- Every property-table entry in Example 2.21, including reciprocal isolation
  and the segment's ambient-space distinction; set operations, closure,
  infinite-union/intersection counterexamples and the supremum limit claim.
- Relative topology, open covers, finite-subcover compactness, its independence
  of ambient subspace, compact sets being closed, and closed subsets being compact.

- Compact finite intersections and nested sequences, the explicit nested-interval
  supremum construction, nested cells, compact cells, their diagonal bound and
  midpoint subdivision, Heine-Borel and the limit-point compactness equivalence.
- Weierstrass, perfect-set uncountability, the perfect-set ball refinement,
  Cantor construction stages and their interval counts/endpoints, displayed gap
  avoidance, compactness, perfectness, uncountability, absence of segments, and
  the measure-zero assertion.
- Separated sets and examples, the exact source connectedness definition,
  real-line interval characterization, and the missing-point separation proof.
- Exercises 1-9: algebraic and irrational cardinality, three-limit-point example,
  derived sets, closure of unions and strict-inclusion example, open/closed plane
  cases, all interior identities and both counterexamples.

- Exercises 10-16: all five proposed distance formulas, discrete-space topology,
  direct finite-subcover proofs, countably infinite derived sets, open-cover
  counterexamples, failure of nested-intersection conclusions without the
  required hypotheses, and the rational square-between-two-and-three example.
- Exercises 17-21: decimal 4/7 sets, a perfect set avoiding every rational,
  separation criteria, uncountability of nontrivial connected metric spaces,
  connected closure versus disconnected interior, and line-segment arguments.
- Exercises 22-30: rational-coordinate density, countable bases and their union
  characterization, corrected separability assertions and finite counterexamples,
  compactness, condensation kernels, perfect/countable decompositions, corrected
  real open-component decomposition, and both forms of Baire's theorem.

Chapter 3, including Theorem 3.55 and Exercises 1–25:

- Metric convergence and divergence, boundedness, all five source examples,
  neighborhood criteria, uniqueness, limit-point approximation, complex limit
  algebra and its error estimates, coordinatewise Euclidean limits.
- Strictly increasing subsequences, finite-range constant subsequences,
  limit-point index selection, compact/bounded subsequence existence, and
  closedness of the subsequential-limit set.
- Cauchy sequences, extended diameters, shrinking tails, closure invariance,
  nested compact singleton intersections, completeness and its closed-subspace
  inheritance, rational incompleteness, and monotone convergence.
- Infinite limits, upper/lower limits as extrema of extended subsequential
  limits, characterization and uniqueness, rational enumeration and alternating
  examples, finite convergence criterion, and preservation of eventual order.

## Disputed source statements

- **Exercise 5.13**, PDF 124 / printed 115. The real power on negative
  inputs needs a convention. The explicit even interpretation has all seven
  thresholds verified. The literal wording remains ambiguous.
- **Exercise 5.25**, PDF 127 / printed 118. A linear counterexample refutes
  perpetual strict descent. The checked version permits termination and
  requires a positive A for the bound involving its reciprocal.

- **Power estimate in 1.21**, PDF 19 / printed page 10, OCR lines 30–33:
  the printed strict bound fails at exponent one. The original remains
  `inventoried`. Supporting lemmas prove the valid non-strict estimate,
  the strict estimate for exponents above one, and a concrete counterexample.
  The existence-and-uniqueness theorem itself is verified in its full scope.
- **Decimal converse in 1.22**, PDF 20 / printed page 11, OCR lines 39–40:
  arbitrary digit representations need not match the preceding greedy rule.
  Repeating nines have value one but do not recover its greedy integer part.
  Boundedness is verified; the convention-dependent converse remains
  `inventoried`. No extra digit restriction was silently added.

- **Positive radius in Exercise 19**, PDF 32 / printed page 23, OCR lines
  54–58: equal centers produce a singleton and require radius zero. The source
  demands strict positivity without excluding that case. The original remains
  inventoried, with explicit corrected statements and a counterexample.

- **Cantor gap containment**, PDF 51 / printed 42, lines 10-15: a negative
  segment cannot contain a gap with the printed positive integer index.
  The positive-index counterexample and integer-indexed containment with the printed size condition are both verified.
- **Separable/countable convention**, Exercises 24-25: finite metric spaces
  satisfy their hypotheses but have no countably infinite dense subset under
  Definition 2.4. Their literal originals remain inventoried with explicit
  at-most-countable corrections and finite-space counterexamples now verified.
- **Unbounded components**, Exercise 29: the earlier definition of segment
  has finite endpoints. The standard decomposition requires unbounded open
  intervals too. The original remains inventoried; the corrected open order-connected
  component decomposition and a counterexample for the whole line are verified.

- **Maximum bound in 3.2(c)**, PDF 58 / printed 49. The enlarged image reads ≤. The earlier strict transcription was incorrect. `PrintedMaximumBound` verifies the actual claim under the original item ID.
- **Factorial geometric majorant**, PDF 73 / printed 64: the strict comparison
  is equality at n=1 and n=2. These counterexamples, the non-strict bound for
  all indices and strict bound from n=3 are verified; the original remains inventoried.
- **Ratio majorant at its initial index**, PDF 76 / printed 67: the strict
  bound for n>=N becomes equality at n=N. Equality at the initial index and
  corrected non-strict/strict bounds are verified; the original remains inventoried.

- **Root-test inconclusiveness**, Remark 3.36, PDF 77 / printed 68:
  the constant-one series has root limit one while the ratio divergence clause
  applies. The valid convergence-test dominance and a counterexample are verified;
  the stronger printed inconclusiveness assertion remains inventoried.

- **Strict Tauberian estimate with zero bound**, Exercise 14(e), PDF 89 /
  printed 80, line 49: the hypotheses permit M=0 but the displayed strict bound
  then fails for the zero sequence. The main theorem, non-strict bound,
  positive-M strict estimate and zero-sequence counterexample are verified.

See `coverage/issues.json` and `REPRESENTATION.md` for exact scope and the
separation between original statements, corrected helpers, and counterexamples.
The checker now rejects promotion of these disputed entries to verified status.

Verified Chapter 3 work now also includes the five special sequence limits
and their binomial estimates; ordered series, the Cauchy criterion, vanishing
terms and the harmonic counterexample; comparison, geometric, condensation,
p-series, logarithmic and iterated-log tests; the factorial-series definition
of e, binomial truncations, Euler limit, strict remainder and numerical error,
irrationality and transcendence over the rationals; and the root/ratio tests,
including absolute convergence and explicit inconclusive boundary examples.
The transcendence proof uses Mathlib's analytic approximation theorem plus a
new integer-polynomial/prime-divisibility argument, fully compiler checked.

Verified work also includes both interleaved root/ratio examples, all inequalities
in 3.37, the extended-real radius and its endpoint conventions, all five power
series examples with boundary behavior, summation by parts, Dirichlet and
alternating tests, absolute convergence, series algebra, the divergent conditional
Cauchy square, Mertens with one absolute factor, and Abel for convergent products.
Remark 3.46 now includes the absolute comparison/root/ratio/power conclusions,
absolute products and rearrangements, and the conditional counterexamples.

Example 3.53 now has an explicit permutation with a proved inverse, increasing
every-third partial sums, a finite partial-sum identity, convergence to three
halves the original sum, and strict separation across 5/6. For Theorem 3.54,
positive/negative decomposition, divergence and vanishing of part terms,
first-crossing overshoot bounds, increasing exhaustive sign enumerations, and
divergence after deleting zero terms are verified. The full theorem constructs
a genuine permutation by alternating finite sign blocks, proves its exact prefix
sums, controls every intermediate partial sum, and establishes the prescribed
extended-real liminf and limsup, including infinite endpoints. It also yields
rearrangement to any real sum and a divergent rearrangement of every conditional
real series. No unfinished Riemann proof obligation remains.

Theorem 3.55 proves preservation of absolute convergence and the sum under
actual permutations, for complete normed groups. Exercises 1–25 include the
converse counterexample for norms; radical limits; affine lower/upper limits;
limsup sums; all four series classifications with denominator validity explicit;
weighted square roots and Abel weights; all four radii and the integer bound;
positive partial-sum transformations with both sparse/constant examples;
positive tail transformations with strict bounds; and absolute Cauchy products.

Exercise 14 includes Cesàro convergence, positive sparse and oscillatory converse
counterexamples, both Tauberian converses, finite identities, integer selection,
and quantitative estimates. The printed strict estimate permits a zero bound
but then fails for the zero sequence; a separate counterexample and the valid
positive-bound estimate are verified. Exercise 15 extends all listed tests to
Euclidean spaces, retaining genuine vector counterexamples via an isometric
coordinate embedding. Exercise 16 proves Newton iteration, strict decrease,
convergence, the exact quadratic error identity, double-exponential bound,
and both numerical estimates for the square root of three.

Exercises 17–18 prove both root iterations, their convergence and the linear
versus vanishing successive-error comparison. The integer-root iteration works
from any positive initial value and agrees with the printed integer-exponent
formula. Exercise 19 proves the series characterization of the existing Cantor
set, with convergence of the defining series. Exercises 20–23 prove the Cauchy
subsequence criterion, nested singleton theorem, Baire theorem and paired-distance
convergence. Exercise 24 constructs an actual quotient of Cauchy sequences by
vanishing distance, proves its isometry to Mathlib's completion, and verifies
its metric, completeness, dense constant-sequence embedding and surjectivity
for complete spaces. Exercise 25 identifies the rational quotient completion
isometrically with the real line, preserving rational values.

## Chapter 4

- 4.1–4.12 cover punctured limits, the sequence criterion, continuity, function
  arithmetic, Euclidean components, polynomial examples and restrictions.
- 4.13–4.21 cover compact images, extrema, continuous inverses, uniform
  continuity, noncompact counterexamples and the half-open circle example.
- 4.22–4.27 cover connected images, intermediate values and their failed
  converse, one-sided limits, and all four discontinuity examples.
- 4.28–4.31 cover monotone side limits and countability, rational jump tags,
  and the construction of strict and inclusive weighted sums for prescribed jumps.
- 4.32–4.34 cover infinite neighborhoods and extended limits. A singleton
  refutes literal finite agreement and uniqueness. The corrected results use
  nontrivial punctured approach. See REPRESENTATION.md for the precise convention.

- Exercises 1–8 include continuous extension, compact graphs, two rational
  plane functions with continuous line restrictions, and boundedness.
- Exercises 9–13 include the diameter criterion, a subsequence proof of the
  compact uniform continuity theorem, and dense extensions by two methods.
- Exercises 14–19 include fixed points, open maps, jumps of floor and fractional
  part, countability of simple discontinuities, the reciprocal-denominator
  example and continuity from intermediate values and closed rational fibers.
- Exercises 20–26 include distance functions, normality, convexity, pointwise
  sums of closed sets and recovery of continuity through compact embeddings.

## Chapter 5

PDF 112–128 covers printed pages 103–119. The first checkpoint includes
5.1–5.19, the associated unnumbered claims and Exercises 1–12. It includes
extended limits in the quotient rule of 5.13, Taylor's remainder on both
orientations of an interval, vector estimates, and the counterexample
to the converse of Exercise 11.

Exercises 13–21 cover oscillatory powers, convexity, the sharp Landau
inequality and its consequences, higher derivatives, moving secants,
a vector Taylor estimate and smooth zero sets. Exercises 22–25 cover
fixed points, cubic iteration, both square-root iterations and Newton's
method. Exercises 26–29 include all delayed square-root solutions and
uniqueness for systems and higher-order linear equations. The two disputed
originals are the only unverified Chapter 5 entries.

## Chapter 6

PDF 129–151 covers printed pages 120–142. The reviewed inventory has
27 numbered sections, three additional claims and 19 exercises before
subdivision. The first checkpoint covers the definitions, refinement
inequalities, Darboux gap criterion, tagged sums, continuous and monotone
integrands, finitely many exceptional points and composition. See
REPRESENTATION.md for the cut-list encoding and discontinuity conventions.

The second checkpoint covers the integral laws, step evaluation, the
series of jumps, reduction to an integrable derivative, inertia examples,
substitution, primitive theorem, fundamental theorem, integration by
parts, coordinate integrals, the vector norm inequality and length.
All reviewed chapter-body entries are verified.

Exercises 1–12 include jumps, dense values, the Cantor function, improper
integrals, Hölder inequalities and continuous approximation.

Exercises 13–19 include the Fresnel limits and convergence, exponential
phase bounds, the strict uncertainty inequality, zeta identities,
Stieltjes integration by parts, the three circle traversals and
reparametrization. No Chapter 6 entries remain pending or disputed.

## Chapter 7

The 29 reviewed pages cover printed pages 143–171. The inventory
has 33 numbered entries, 14 additional claims and 26 exercises before
subdivision. The first checkpoint includes the opening counterexamples,
uniform convergence criteria, limit interchange, Dini's theorem and
completeness of the space of bounded continuous functions.

The second checkpoint covers uniform integration and differentiation,
the triangular wave series, selection and equicontinuity, polynomial
approximation including convolution, and the real and complex
Stone–Weierstrass theorems. Exercises 1–19 now include the series examples,
Helly selection, Schoenberg's space-filling curve, vector integration,
compactness of families and the obstruction to subsequence convergence.
Exercises 20–24 cover vanishing moments, polynomial approximation on
the circle and in quadratic seminorm, iteration for the absolute value
and the distance-function construction of a completion.
Exercises 25–26 establish existence on the whole time interval for
continuous bounded scalar and Euclidean fields. The polygon construction,
compactness argument, residual estimates and limiting integral equation
are checked separately. All 26 exercises have verified entries.

## Chapter 8

The first checkpoint covers power series, Abel limits, double sums,
Taylor reexpansion, uniqueness and the exponential through equation (35).
The second covers 8.6–8.9 including recovery of Fourier coefficients,
conjugate symmetry and the unit circle length calculation.
All 32 Chapter 8 pages and 31 exercises have been reviewed. The third
checkpoint includes both orthonormal systems, best approximation, Bessel's
inequality, finite Fourier energy and the Dirichlet kernel formulas.

The fourth checkpoint covers local Fourier convergence, periodic
approximation, Parseval, the gamma and beta integrals, Bohr–Mollerup,
the trigonometric substitution, Gaussian integral and duplication formula.

The fifth covers Stirling’s formula for real arguments and factorials,
including the logarithmic correction, two substitutions, uniform Gaussian
limit on compact intervals and domination. The printed strict lower bound
in 8.22(c) remains disputed. Its corrected form and counterexample compile.

Exercises 1–10 cover smooth flatness, iterated series, exponential and
trigonometric limits, the exponential functional equation, sine bounds,
Euler’s constant and divergence of the reciprocal prime sum. The estimates
prove 0.5772 < γ < 0.5773 and give the exact threshold m ≥ 44.
The finite Euler product comparison in the hint is included.

Exercises 11–14 cover the Laplace limit, pulse coefficients and series,
the sinc-square integral and odd reciprocal squares, the sawtooth
Parseval evaluation and the quadratic cosine series.

Exercises 15–16 establish the Fejér kernel and its estimates, the
convolution identity, uniform convergence on the period and convergence
to the midpoint of the one-sided limits at a jump.

Exercises 17–20 cover the coefficient bound and midpoint theorem for
monotone data, localization, both sign inequalities, irrational
rotation averages, and the chord and tangent integral bounds for Stirling.

Exercises 21–22 compare the absolute sinc integral with harmonic sums
and bound the error in the normalized Dirichlet integral. The Newton
series uses descending Pochhammer coefficients, a differential equation
and a positive-parameter gamma specialization.

Exercises 23–29 compute winding by endpoint differences of continuous
logarithms. The integral formula uses a continuous derivative and right
derivatives on the half-open interval. Close trigonometric approximants
have the same index by the slit quotient criterion. A global logarithm
forces all circle indices to vanish for a nonvanishing plane map.
Radial projection extends disk data to the plane. Normalized displacement
reduces the fixed-point theorem to the antipode theorem.
Exercises 30–31 use the real Stirling limit, a square substitution in the
beta integral and the gamma ratio at shift 3/2.

Chapter 9 through 9.8 covers subspaces, bases, dimension, linear maps,
operator norms, stability of invertibility and continuity of inversion.

Sections 9.9–9.19 use basis matrices and entrywise estimates. The
punctured increment limit in (14) is equivalent to HasFDerivAt. The
coordinate partials use line derivatives along Euclidean basis vectors.
The two discontinuous examples reuse Chapter 4. The continuous
counterexample uses the minimum of absolute coordinates, whose
restriction to the diagonal is absolute value. Gradient and convex
increment bounds use the Euclidean and operator norms.

Sections 9.20–9.29 use coordinate segments and a telescoping sum
for the continuous-partials criterion. Theorem 9.23 uses nonemptiness
when choosing a starting point. The empty metric space refutes the
literal statement under Definition 2.15. The correction and counterexample
are separately checked. Inverse function neighborhoods are restricted
to the open domain. The implicit function proof inverts the augmented
map on a product, whose product norm induces the same topology as
the finite Euclidean norm. Either plane variable can be placed first.
The five-variable example computes the two blocks and all six entries
of the solution derivative.

Sections 9.30–9.32 use linear kernels, range dimensions and projections.
The coordinate change has identity derivative at the base point.
Rank-nullity gives equality of the relevant kernels. The transformed
map is constant on convex slices. Shrinking the inverse neighborhood
allows a single affine section to give a smooth graph on the projected
open set. Graph values lie in the projection kernel.

The determinant expansion sums over all tuples, with repeated indices contributing zero. The mixed-partial argument uses two applications of the mean value theorem on a rectangle. Theorem 9.42 uses the Chapter 7 uniform-limit theorem for the Riemann–Stieltjes integral. In 9.43 the Gaussian integral uses differentiation under the integral and integration by parts. The undivided differential equation holds for all real parameters, while division in (109) requires a nonzero parameter.

Exercises 1–5 use real submodules and Riesz representation. Exercise 6 uses total division at the origin and tests the diagonal. Exercise 7 telescopes changes along coordinate segments using a separate bound for each partial. Exercise 10 only needs the segment between the two points to lie in the domain. Removing the vertical axis gives a counterexample without this condition.

Exercise 12 uses real triples for points and pairs of angles for the compact parameter space. The two coordinate derivatives encode the gradient test for the smooth components. The speed identity sums the three squared velocity components explicitly to use the Euclidean metric. Exercise 13 differentiates the squared norm to prove tangency to the unit sphere.

In Exercise 14 the quotient is homogeneous. Its restriction to every differentiable curve is differentiable and preserves continuous differentiability, even at zero velocity. Exercise 15 separates line minima from planar minima via a smooth factor along each line and an explicit parabola. Exercise 16 uses negative derivatives arbitrarily near zero and the intermediate value theorem to refute local injectivity.

Exercises 17 and 18 identify the real plane with the complex numbers. Restriction of scalars yields the two real columns of each differential and hence the Jacobian. The square map has a local inverse centered at every nonzero input, including the specified imaginary point. Exercise 19 isolates the affine branches u = 0 and u = 3. Exercise 20 expresses the graphical interpretation as the image of the zero curve under (x,y) ↦ (f(x,y),y).

Exercises 21 and 22 characterize both coordinate graphs locally, proving failure at crossings and folds independently of the implicit function criterion. Exercise 24 has elliptical range because the second component lacks the factor two. Exercise 25 uses a section defined on the range itself. Exercise 26 reuses Theorem 7.18. Exercise 27 distinguishes the order of the mixed partials at zero and proves discontinuity there.

Exercise 28 uses the interval integral of continuous triangular slices. Exercise 29 gives the recursive characterization of higher regularity, then proves invariance under list permutations by adjacent swaps using 9.41. Exercise 30 expands the multilinear derivative, controls the normalized remainder using a local operator norm bound and counts tuples by taking coefficients in an additive monoid algebra. Exercise 31 is false as printed. In every dimension with two distinct coordinates, the polynomials xᵢ² ± xⱼ⁴ have zero gradient, the same quadratic Taylor polynomial and a nonzero second partial. One has a minimum and the other has no local extremum at zero.

Chapter 10 uses finite real coordinate functions with the product topology and product volume. Updating one coordinate preserves the cell. The fold integrates the last coordinate first, and intermediate values depend only on the remaining coordinates. Fubini justifies adjacent swaps. The separated-product algebra and the positive-volume approximation estimate are checked separately, so the main proof also handles degenerate cells. Integrating an integrable function successively in the standard order agrees with the product measure integral. This identifies the whole-space integral for continuous functions supported in a cell.

The simplex proof bounds the discrepancy on each slice by a strip of length δ. Zeros of the integrand can disconnect the actual discrepancy set (SIMPLEX-CUTOFF-GAP). The checked example and corrected estimate accompany uniform slice convergence and independence of order. Primitive maps overwrite one coordinate. The derivative row formula yields the determinant by Cramer's rule applied to the identity matrix.

Coordinates are zero-based. An equal-index swap supplies the identity case. Neighborhood statements use eventual equality at the origin. The local factorization folds the primitive list from the left and the flip list from the right, preserving (16) and both length constraints. The partition proof uses nested metric balls, a finite subcover, continuous cutoffs and the partial-product identity (29). Only indices below the finite bound occur in the partition.

For (31), the right side is extended by zero outside E. Mathlib's change of variables theorem on measurable sets supplies the integral identity. Chapter 9 openness yields continuity of the inverse and compactness of the transformed support. The sign comparison in dimension one explicitly requires nonzero nonnegative data, since the zero function cannot give strict signs. The translated factorization, chain rule, and subordinate summands are checked separately. Smoothness on compact sets requires an extension agreeing on the set.

Surfaces are parametrizations on compact domains. The integral takes a representative smooth near the domain, using signed Jacobians of the selected coordinates. Coefficient arrays range over ordered tuples with repetitions. The line formula uses the measure-preserving identification of one real coordinate with ℝ. The ellipse and ball computations compare the form integrals against independently computed volumes.

Equality of forms tests all admissible parametrizations represented by maps smooth near the domain. It is independent of literal equality of coefficient arrays. Integrability on compact domains justifies additivity. Row permutations and repeated rows of the coordinate minors give antisymmetry and vanishing above the ambient dimension.

Increasing indices are strictly monotone tuples. Sorting uses a finite permutation whose inverse has the Chapter 9 signature. Summing the signed coefficients over each sorting fiber gives a continuous standard presentation with identical surface integrals. The counting proofs identify increasing tuples with subsets and each fiber with the full permutation group.

The uniqueness proof integrates on a small closed ball for the maximum norm, hence on a cell. The translated coordinate embedding has exactly one nonzero increasing minor. Multiplying the selected coefficient by its value at the center gives the required positivity for either sign. The contrasting nonstandard example uses both orders of two distinct coordinates.

The wedge concatenates ordered indices, splitting a result tuple at the degree of the first factor. This realizes (57) before collection. A leading partial derivative implements (60) on a standard presentation and extends linearly to ordered arrays. The graded rule uses a cyclic permutation of the leading block. For the second derivative, terms paired by swapping the first two indices cancel by Hessian symmetry. The pullback expands products of component partial derivatives.

Pullback respects addition and concatenation. In commuting it with differentiation the terms containing second derivatives cancel under an index transposition. Chapter 9's determinant sum over all tuples identifies the pulled coordinate volume, giving the formula for a transformed surface integral on a measurable parameter domain. Affine simplexes use ordered vertices and the standard simplex from 10.4.

For 10.27 an augmented vertex determinant supplies the permutation sign. Variable coefficients also change evaluation points. The proof explicitly substitutes the induced permutation of barycentric weights, which maps the simplex bijectively to itself with absolute determinant one. Signed lists retain repetitions in chains. Boundaries restrict to the ordered standard faces with alternating signs. Smooth simplexes use C² representatives near the domain.

The two triangles meet on a null set. Opposite diagonal edges cancel in the chain integral. Parametrizing the sphere gives two constant paths and a meridian traversed in opposite directions. The general independence assertion on PDF 280 uses Stokes and approximation by smooth forms, as described below.

Fubini and the fundamental theorem evaluate each coordinate slice. A cofactor expansion handles arbitrary index tuples, including repeated indices. Pullback reduces the smooth simplex to the standard one and list summation gives the chain identity. The proof also covers the zero-dimensional faces of an interval.

Stokes and change of variables prove equality on smooth tests. Chapter 7's real Stone–Weierstrass theorem gives dense smooth restrictions on the compact image, and continuity of both boundary integrals extends equality to arbitrary continuous coefficients. This proves the independence assertion on PDF 280.

Exactness uses a C¹ primitive and equality of forms by integrals. A C¹ exact form is closed even without assuming its primitive is C². Smooth tests give the double-boundary identity, density extends it to continuous tests, and integrals over arbitrarily small affine simplices detect the differential. The symmetry criterion, potential characterization and closed C¹ loop identity follow for one-forms.

The angular and solid-angle forms are closed off the origin and have integrals 2π and 4π respectively. A global primitive would force zero, by the loop formula for the circle and by opposite-face cancellation on the sphere parameter rectangle. Stokes rules out a bounding chain in each punctured space.

A smooth selection over the projection supplies a base point on each fiber. Convexity keeps the segment from that base point in the open set. Its integral over the unit interval incorporates the signed coordinate difference. Differentiation under the integral and the fundamental theorem give the prescribed partial and the vanishing higher-index partials.

For 10.39, the proof uses radial averaging and contraction so it never assumes that the C¹ primitives supplied by 10.38 have continuous second derivatives. The coordinate filtration, vanishing partials and auxiliary coefficients of (118)–(123) are recorded separately. The final induction in the book is replaced by the radial identity. For 10.40 a smooth right inverse suffices. For 10.41 sorting coordinates triangulates a cube, and affine scaling and a signed substitution formula give the chain for each cell. A degenerate cell has zero volume.

The scan on PDF 290, line 45, requires a C² vector potential in 10.43(b′). Exactness directly supplies a C¹ potential, proved as a separate consequence. The C² conclusion is refuted by a field on all of ℝ³. For 10.43(a′), the specified gradient determines all first derivatives, so the scalar potential gains the required derivative. Surface area uses Euclidean length, and tagged box convergence justifies weighted tangent-plane approximation. The torus change of variables uses interior injectivity with a null boundary.

Vector Stokes uses signed surface chains with the boundary convention of 10.30. Divergence uses the positive decomposition of 10.31. Exercise 1 works for compact sets via bounded measurable slices. Exercise 2 indexes the first bump by zero and derives local unboundedness from Fubini and the unequal iterated integrals.

The normalized factorization uses a local inverse at each step and keeps the derivative equal to the identity. The two-dimensional swap obstruction requires no differentiability. Smooth cutoffs use a ratio of functions with prescribed open supports. The parallelogram is the affine image of the closed unit square with all four vertices checked.

The polar and strip maps use real pairs with product Lebesgue measure. Polar angles range over the full closed interval [0, 2π]. Null frontiers justify ignoring duplicated seam values. Absolute integrability suffices for Exercise 10. The Gaussian calculation uses the radial substitution of Chapter 8, and the strip calculation derives the beta identity directly from the gamma integrals.

Exercise 12 uses division by zero only as a total extension on exhausted boundary coordinates. The inverse is differentiable on the simplex interior, where its denominators are positive. The moment integral factors into beta integrals with telescoping factorials. In Exercise 22(c), the radial flux form needs the cone to avoid the origin. Exercise 23(d) is open ended.

Boundary cancellation is equality against every real-valued test on the surviving simplices. The two orders of omission form an involution. In Exercise 17 the coefficient w is −1 for the oriented sum and +1 for the difference. The cube uses the decreasing-coordinate chambers, with the twelve boundary triangles grouped as six coordinate faces.

Exercise 21 links angular periods with Chapter 8 and separately obtains the homotopy result from local arctangent derivatives. The cone identity in 22(c) uses a total extension assigning zero flux coefficients at the origin, agreeing with the original form wherever defined. The second proof of radial invariance commutes pullback with exterior differentiation off the axis and discards the null frontier. ExactTransport now allows unequal source and target dimensions in its pullback helpers.

Exercise 23 uses coordinate selections and alternating determinants. The recursive primitive uses a convergent improper integral. In dimension at least two the boundary of the simplex with vertices the negative all-ones vector and the coordinate vectors detects nonexactness by positive flux. For the open-ended generalization, radial rescaling with radial derivative terms preserves the angular form.

Exercises 24–26 use triangle Stokes and differentiation of a segment integral at its source. Smooth stopped paths can be joined without corners, giving a well-defined period potential on each reachable class even for continuous coefficients. Two slit-space primitives differ by a constant on the connected complement of the axis, so they glue without needing a spanning surface.

The coordinate primitive works for any convex open domain preserved by the two coordinate resets, including the specified open box. Taking base height zero yields the off-axis solid-angle potential. The annular calculation uses the original parameter rectangle and its four signed sides. The section proof records dependence on the earlier coordinates, and the normal determinant uses columns as printed.

The Green identities use weighted gradients and their antisymmetric difference. The planar boundary form uses the outward conormal (dy, −dx). Harmonic uniqueness is proved on any compact subset with vanishing frontier data by a quadratic perturbation and a linewise second derivative argument. This avoids requiring vanishing on internal simplex faces.

For Exercise 32 the cut rectangle is injective after removing one vertical side. Every continuous vector field along its centerline fails transversality somewhere, by the sign reversal of the cross product. The projected spirals have winding numbers +1 and −1. The two vertical traversals agree, and the angular periods are zero on the parametrized boundary and 4π on the single geometric edge.

Rudin's ring definition permits the empty family. A nonempty ring agrees with Mathlib's IsSetRing. Set functions take EReal values, with a finite witness and a common choice of excluded infinity. Countable additivity requires convergence of ordered partial sums for every disjoint enumeration whose union lies in the domain. The rearrangement result of Chapter 3 then forces absolute convergence for finite limits.

Boxes are products of bounded order-connected subsets of the line. The four endpoint choices are equivalent to that definition. Coordinate cuts give a semiring, whose finite unions admit disjoint partitions. Product volume is a witness of decomposition independence. Regularity follows for any locally finite Borel measure by first approximating compact subsets of boxes by their coordinate hulls. The Stieltjes construction uses right limits and a one-coordinate product. At coincident endpoints the printed open-interval formula can be negative, as verified for the unit step. See STIELTJES-EMPTY-JUMP.

Outer content uses infinite cost outside the open elementary family. Compact subcovers give agreement with the original finite content. The proof identifies finite approximation with finite Carathéodory measurable sets via tails of near-minimal covers. Exhaustion by cubes then gives exact agreement of the two measurability predicates. The quotient uses an extended metric since the real line is infinitely far from the empty set. See MEASURE-DISTANCE-INFINITE.

Volume agrees on arbitrary subsets with the outer content from elementary boxes. Borel generation is proved for sigma-rings by first deriving membership of the whole open space. The Cantor calculation uses the Chapter 2 construction. Definition 11.12 retains the sigma-ring case separately from measurable spaces with a measurable universe.

Strict and weak real tests recover Borel measurability into EReal by rational density. For 11.18 a rational-translation transversal inside a positive compact set of irrationals is not Lebesgue measurable. A continuous binary coding on that compact set embeds it into the null Cantor set. Tietze extension and the indicator of the coded transversal give the composite on the real line with the completed measure. Simple means finite range even without measurability. The signed dyadic truncations in (50) have error below 2⁻ⁿ once the cutoff covers the absolute value.

Definitions 11.21–22 use restriction of measure for integration over a set. The nonnegative integral is the supremum over finite-valued nonnegative simple minorants. The signed expression has separate predicates for defined and integrable. Only under the latter condition is the real representative used to evaluate it. Almost everywhere convergence in 11.32 gives a measurable representative via limsup. On incomplete spaces the proof asserts measurability-dependent integrability of the actual limit when measurable.

For 11.33 the interior steps use right-closed cells and are zero outside (a,b]. The single endpoint a has measure zero. Chapter 6 supplies the sums and arbitrarily fine partitions. The limiting envelopes agree exactly at continuity points off the partition vertices in the interior. The complex integral is identified by its two real components. The L² norm agrees with the norm of the almost everywhere equivalence class. Exercise 18 has an additional verified zero-function counterexample at this checkpoint. See SCHWARZ-ZERO.

The square mean arguments use Lp ℂ 2 μ as the quotient. Chapter 8 already gives the normalized trigonometric energy identity for MemLp, and the new proof transfers it to the unnormalized norm and proves uniqueness almost everywhere. The geometric subsequence has absolutely summable increments almost everywhere. NULL-MODIFICATION records the incomplete-space caveat at PDF 339. On the trivial sigma-algebra with zero measure a nonconstant modification of zero need not be measurable. Measurable replacements preserve the norm. Riesz–Fischer and Parseval use the complex inner product linear in its second variable.

Exercise 7 uses the total Stieltjes weight of cells with large oscillation for arbitrary increasing integrators. The endpoint charge adds an ultrafilter limit from the right at zero to length on (0,1]. The intervals (1/(n+1),1] rule out a countably additive extension. The sine limits use the normalized modes of Chapter 8 and Bessel’s inequality. Exercise 18 includes the zero first function as a separate equality case. The counterexample to the printed criterion remains in `Square`.

## Regularity investigation

The [counterexample](RegularityArgument.md) uses the planar divergence condition. The nested strip construction forces a lower bound on second derivatives. Geometrically damped examples on disjoint windows give a single C¹ datum with no C² divergence representation. Its lift refutes the precise assertion on PDF 290, with both maps in the equivalence chosen to be the identity. The separate C¹ vector potential theorem remains verified.

## Corrected formulations

The correction register links 24 reviewed statements to 41 theorem declarations, including multipart results. Those theorems already count among the source and supporting declarations. The 13 new supporting results include the decimal convergence and greedy truncation criteria, the zero-curvature Newton estimate, the exact Stirling cutoff, the nonsingular second-derivative test, and three measure-theoretic corrections. All original items, verdicts and counterexamples retain their existing IDs and statuses.

## Validation

PowerShell and Git Bash cascades passed through the book and author (4,032 jobs each). All 33 Rudin checker tests passed. The shared compiler audit checked 3,737 declarations and 7,474 constants including their direct aliases. Its only axiom dependencies were `propext`, `Classical.choice` and `Quot.sound`. The Rudin README rule now checks the tracked navigation file at 514ac64 with normalized line endings. No shared document changed.

The resolution audit requires all ordinary entries and helpers to be verified, with separate verified evidence for each disputed item. It covers 23 mathematical review issues plus the two inventory and OCR tasks. The strict literal-proof check still fails on the 24 disputed originals. No source entry is awaiting mathematical investigation. The PDF and OCR remain outside Git.
