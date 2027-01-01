# Representation — Mathematical Analysis I

Use the edition and page table in [SOURCE.md](SOURCE.md). Chapter 1 covers
PDF 22–55, printed 1–34; Chapter 2 covers PDF 56–99, printed 35–78;
Chapter 3 covers PDF 100–169, printed 79–148; Chapter 4 covers PDF
170–191, printed 149–170; Chapter 5 covers PDF 192–350, printed 171–329;
Chapter 6 covers PDF 351–428, printed 331–408; Chapter 7 covers PDF
429–446, printed 409–426; Chapter 8 covers PDF 447–563, printed 427–543.
The namespaces are `Zorich.MathematicalAnalysis1.Chapter01`, `.Chapter02`,
`.Chapter03`, `.Chapter04`, `.Chapter05`, `.Chapter06`, `.Chapter07` and `.Chapter08`.

## Reading the inventory

- `exercise_1_3_8_a_4` means §1.3, Exercise 8(a), Example 4. Repeated
  labels are local to their section. `p039_l41` is a stable PDF page/line
  identifier; its inclusive source span can also include the setup. A
  cross-page span ends at the indicated line on the last page.
- The [manifest](coverage/manifest.json) counts source declarations, not
  helper definitions, auxiliary lemmas or the direct PascalCase aliases.
  `implemented` means a written construction or proof script;
  `referenced` means transparent reuse of Lean, Mathlib or earlier
  declarations in this book. A
  source item with multiple clauses can have one conjunction or equivalence.
  For instance, `exercise_1_3_5_ab` joins (a) and (b); (c)–(e) each give
  an equivalence with (a).
- Unresolved originals have no declaration or alias. The
  [issues register](coverage/issues.json) links each obstruction and
  correction separately, including explicit domain clarifications. Its
  exclusions identify exposition and review-only links to material
  already indexed, not skipped mathematical problems.

## Chapter 1

**Logic and notation.** Use classical `Prop`, with Boolean truth tables
checked by cases. The letters in Table 1.1 have no assumed truth values.
The integral notation is a mesh-limit predicate for increasing intervals,
not a claim that all functions are integrable. A partition has points
`x 0` through `x n`; tags and widths run from 1 through `n`, including
both endpoints of each tag interval. Equal endpoints permit an empty sum.
The limit example uses `𝓝[≠] a` and target `𝓝 A`, matching the inequalities
and subsequent negation rather than the reversed display.

**Sets and diagrams.** The book's plain inclusion is `⊆`; proper inclusion
is `⊂`. `Set α` fixes an ambient type. Use `M \ A` for relative complement,
retaining membership in `M` throughout both De Morgan arguments; use `Aᶜ`
when the whole type is the ambient set. Predicate sets of a fixed type
do not give unrestricted internal comprehension. The seven figures are
represented by membership conditions, containments, image identities and
composition, not drawings. Cartesian geometries use closed segments, a
unit circle and closed disk, with product tori in four coordinates; square
diagonals are images of the repeated-coordinate map.

**Mappings and relations.** Domain and arrival are part of a function's
type. Subtypes express restrictions; `Set.range` records attained values.
Inverse images need no inverse. A bijective rule gives an `Equiv` and its
inverse. Relations use `SetRel`, with `R.comp S` meaning first `R`, then
`S`. Single-valuedness gives a map on the occupied domain; a graph over
the entire departure type additionally requires totality. Reflexivity
on the occupied carrier is distinguished from reflexivity everywhere.
Parallelism includes coincident lines. The order of repeated composition
uses `Function.iterate`, including the zeroth identity.

**Models and classification.** Radius and resistance are strictly positive.
Coordinates use `(x,t)` and the Lorentz inverse assumes `0 < c`, `|v| < c`.
The unguarded formula is just a term: Lean's totalized division and square
root do not extend its physical domain. The exercises retain empty and
singleton cases. Curves are parametrized on `[0,1]`, extended constantly
outside it so that outside values cannot distinguish paths. Length is
`eVariationOn` converted to a real only on the rectifiable subtype.
Reparametrization with pauses preserves length but need not preserve a
path. The divergent example uses a planar oscillating graph and the
harmonic series; the product metric already gives a lower bound from
the vertical coordinate.

Configurations are arrays indexed by `Fin n` and `Fin 3`; no norm is
assumed on the array in counting or classifying bare functions. Without
a prescribed motion, potential or allowed phase set, there is no unique
classification. The cardinality example is set-theoretic, not a claim of
continuous bijective motion. Conservation is along trajectories, not
across all initial conditions. Stability uses forward orbits; invariance
under one fixed bijection uses full two-sided orbits, without a closure
assumption. The autonomous-flow proof uses global existence and uniqueness
of trajectories, not a postulated composition law.

**Cardinals and internal sets.** Compare types in one universe by
`Cardinal.mk`. The positive integers are `ℕ+`; zero-based `ℕ` indexes
iterates and models the book's `N₀`. The interval bijection is given
both by Schröder–Bernstein and directly by an affine injection and
displacement of its difference layers, starting at zero.

The eight set principles are properties of Mathlib's `ZFSet`, not added
logical assumptions. Pairs use the Kuratowski encoding. Intersection is
bounded by the union, so the empty family gives the empty set. The least
inductive set is separated inside one inductive witness. For Exercise
3(a), induction comes from that leastness: transitivity and the union
of a successor give cancellation without using foundation, replacement,
cardinality or choice. The cardinal computations in 3(b) are separate.
**Independence of choice.** The supplied argument for `p050_l28`
(printed p. 29, PDF 50:26–29) proves semantic independence for
the seven numbered principles exactly as listed on PDF 48–50.
The book next describes the first-order language on PDF 50–51.
[SetFormulas](Chapter01/SetFormulas.lean) uses equality and membership
on tuples of variables, with falsity, implication and universal
quantification as a complete classical basis. Separation and
replacement apply to all such formulas and arbitrary finite tuples
of parameters. Quantifiers range over the whole model. This distinction
matters for independence because external predicates need not be
first-order definable. The earlier construction in `ZFSet` allows
arbitrary external predicates, so it supplies all the required
instances in the positive model, as well as a choice set using
ambient choice.

The argument for the negative model exploits the absence of
foundation in the seven principles. It makes no independence claim
for a system extended by foundation. [ChoiceCodes](Chapter01/ChoiceCodes.lean)
takes countably many disjoint pairs of distinct codes, none a
singleton. Exchange each code with its singleton in the map giving
a set's members. This bijection retains extensionality and makes
each distinguished point its own sole member. Every other membership
step decreases the ambient rank. Thus the exchange of two points
in one row extends recursively to an involution of the universe.
The extensions commute and preserve the new membership relation.

[SupportedSets](Chapter01/SupportedSets.lean) retains a set if it
and every set reached by finitely many membership steps are each
fixed by exchanges in all sufficiently late rows. Each set may have
its own bound. A small family of retained sets belongs to the model
if its membership test is invariant under all sufficiently late
exchanges. Apply this to pairs, unions and the internal power set.
Induction on formulas proves invariance when the parameters are
fixed. Finitely many parameters have a common bound, giving
separation and replacement. Uniqueness supplies a small ambient
bound for the replacement image.

[ChoiceIndependence](Chapter01/ChoiceIndependence.lean) constructs
the empty set, successors and their inductive range, all fixed
under every exchange. The rows also form a set and are disjoint
nonempty pairs. A proposed set of representatives would be fixed
by some late exchange, hence would contain the opposite of its
chosen member on that row. This contradicts uniqueness. The two
models show that neither the eighth principle nor its negation
follows from the first seven.

## Chapter 2

**Abel’s theorem.** PDF 57:32–33 (printed p. 36, footnote 1) records
the result without a proof. The supplied argument in `GeneralEquation`
uses the Galois criterion in `Notes`, beyond the preceding field axioms.
Take n independent indeterminates over ℚ as roots in the rational
function field. The transpositions carrying a fixed index to the
other indices enumerate its orbit once. The orbit polynomial is
therefore the product of the n linear factors. Vieta’s formulas
identify the lower coefficients with the elementary symmetric
functions up to sign. Their algebraic independence verifies the
generality of this monic equation. Dividing by the leading coefficient
puts a general degree-n equation in this form.

Every permutation fixes the symmetric field, which contains all the
coefficients. Restriction to the splitting field distinguishes the
permutations on the individual roots and gives all automorphisms.
The orbit polynomial is irreducible over the field of symmetric
rational functions. For n ≥ 5 its Galois group is nonsolvable,
so no root can be expressed by radicals over this field.
Particular equations may still admit radical solutions.

**The real axioms.** `definition_2_1_1 K` asks for separation of two
nonempty ordered subsets of a linearly ordered field. The arithmetic and
order laws are properties, not new logical assumptions. In `Models` an
instance of conditional completeness is constructed from separation,
using zero only for otherwise unspecified extrema. The cut maps then
give categoricity. `Notes` distinguishes existence of the ambient real
model from an internal construction from the Chapter 1 set principles.
The two displayed extremum tests require independent approximation
clauses: nesting them under membership would admit every candidate for
the empty set. For `[0,1)` clip a midpoint witness at zero when necessary.

**Construction inside the set universe.** The supplied proof of
`p060_l14`, printed p. 39, PDF 60:14–18, is a semantic implication
from the set principles to the real axioms. [SetCodes](Chapter02/SetCodes.lean)
abstracts the first six principles of §1.4.2 in their Chapter 1
representation and verifies them for the Chapter 1 interpretation.
In particular, PDF 48 gives separation for any property, represented
in `axiom_1_4_2` by a predicate on the universe. This full property
interpretation matters. The theorem does not assert a derivation in
a formal first-order proof calculus with a syntactic separation schema.
No replacement or internal choice principle is needed. Kuratowski
pairs are bounded by the double power set of the union. All products
and graphs used below can therefore be formed by separation.

[InternalNumbers](Chapter02/InternalNumbers.lean) separates the
intersection of all inductive sets within a witness to infinity.
Transitivity of each numeral and exclusion of self-membership
prove injectivity without foundation. Code a reduced rational by
a nested pair containing the positive and negative parts of its
numerator and its denominator. The rational Cauchy construction
then uses subsets of N × Q for graphs and subsets of the set of
Cauchy graphs for equivalence classes. The indexing types ℕ, ℚ,
`CauSeq ℚ abs` and ℝ describe these codes in Lean. Mathlib’s ℝ is
the quotient construction on rational Cauchy sequences. The proof
checks graph entries, class membership by sequence equivalence,
and exhaustion by classes. It selects no representative of a class.

[InternalFields](Chapter02/InternalFields.lean) transfers arithmetic
and comparison to the members of each field carrier, with internal
sets for the two operation graphs and the order graph. For reals,
the sequence laws identify addition, multiplication and order on
representatives. For axiom IV map the two inhabited ordered families
into the rational Cauchy completion, apply `completeness_2_1` there,
and return the class of the separator. This works for all families
of members and hence in particular for internal subsets.
`real_model_of_set_model` records the resulting relative model
existence implication in the same universe.

**Numbers and coordinates.** `Numbers` takes the intersection of all
successor-closed subsets containing one and identifies it with the image
of `n ↦ n + 1` from `ℕ`. Closure alone allows the empty set. Integer and
rational representatives are cast into `ℝ`; division as a fraction
requires a nonzero denominator. Arbitrary equal fractions have equal
cross products; integral scaling follows from primitivity of the first
pair. The rational enumeration uses a least positive denominator.
The square-root perturbation uses the identity `3st = 2 − s²`.
Coordinates are affine; monotone additive calibration gives uniqueness,
whereas additive translations alone allow a rational-linear shear.
An interval neighborhood is itself an open interval, not an arbitrary
superset of one. Common weak signs include zero in the equality cases.

**Errors and notation.** An error pair stores `none` at a zero measured
denominator. Measured quantities in the table are exact decimal inputs
for checking the quoted bounds, not physical assertions. The corrected
product bound uses both errors and the quotient bound keeps its divisor
correction. In `Positional` the order is the integer `p` for the half-open
cell `[q^p,q^(p+1))`. This part works for real `q > 1`; digit alphabets
use integral `q ≥ 2`. Divide by `q^(p+1)` before `Real.digits`, so index
zero carries rank `p`. A regular word has nonmaximal digits arbitrarily
far out. Requiring a nonzero first digit makes the order unique for
positive inputs. Zero has its own stream and negative inputs use a sign.
Thirds exhibit an unresolved carry under truncation, both for addition
and multiplication. In the cut model put rational equality on the lower
side; the upper class must have no least element.

**Problems in §2.2.** `InductionProblems` uses binary trees for brackets,
finite Euclidean division chains, prime descent, periodic residues and
the Liouville series. The binomial theorem uses Mathlib's induction
via Pascal's recurrence. `OrderProblems` states extrema comparisons
only when the relevant bounds exist. `Models` records the leading-sign
orders by strict positive cones, with `p089_l45` giving the comparison
rule. The element `X` exceeds every natural cast in the rational-function
field. The quadratic comparison uses unique rational coefficient pairs.

`Computation` reports nonzero binary magnitudes; the sign is independent
and the stored exponent is `p + 1`. The senary operation in 26(d) is
computed as both addition and multiplication. Balanced ternary may
require another position. The balance model uses equal-sized pans,
with light and heavy interchanging the two tip results. Three weighings
distinguish thirteen identities if the last, unweighed coin needs no
sign determination, or twelve with signs. After the first weighing,
two outcomes remain to be recorded, with nine possible traces; the
last pan placement can depend on the preceding answer. Telephone numbers
are seven positions including leading zeros. Whole-rank counts use
natural division; the real-exponent efficiency graph is separate.

**Straightedge and compass.** Start with the origin and the unit point
on the first axis. A construction marks intersections of nonparallel
lines, of a line and a circle, or of circles with distinct centers.
A radius can be copied from any previously marked pair. Tangencies
are allowed. The normal and tangential components of a radius reduce
the line–circle case to adjoining a square root. Subtracting two
circle equations reduces their common points to that same case.
This gives a necessary field condition on constructed coordinates.

**Completeness.** Index zero is the first interval, hence the number of
bisections. `CC` concerns inhabited closed intervals, `HB` uses indexed
open interval families and `BW` uses infinite intersection with every
interval about a point. The latter test is compared with `AccPt` and
punctured neighborhoods. `Completeness` proves equivalences over a
generic ordered field: finite covers yield limit points, limit points
force Archimedes and nested intersection, and Archimedean bisection
recovers separation. The rational square cut rules out all three
principles for `ℚ`.

**Cardinality.** The book's countable is denumerable; `Set.Countable`
means at most countable. Subtract one from each coordinate and the
output in the triangular pairing. The direct interval maps normalize
affinely, using the Chapter 1 displacement when endpoints must move.
Exercise 6 uses one finite index set for both displayed index letters.
For the Cantor construction, `digitStage false` permits either ternary
expansion and gives closed thirds, while `digitStage true` uses the
regular fractional expansion and gives half-open thirds. In particular
one third and one distinguish the two readings. Both infinite subsets
have continuum size; the binary comparison counts values rather than
assuming unrestricted binary representations are unique.

**Parallel postulate.** In §2.4, printed p. 77, PDF 98:9–10,
Zorich compares the preceding independence question with the
parallel postulate. He specifies no formal language of geometry.
The supplied proof of `p098_l09` uses the plane axioms in
[Pierre Boutry, Appendix B, Table B.1](https://publication-theses.unistra.fr/public/theses_doctorat/2018/Boutry_Pierre_2018_ED269.pdf#page=153).
It proves semantic independence by exhibiting two models satisfying
A1–A9 and full set continuity A11 that disagree on Euclid’s axiom A10.
The preceding cardinality definition is context for the analogy.
No independence result about set theory is used.

[NeutralGeometry](Chapter02/NeutralGeometry.lean) restricts the
point quantifiers to a domain of real coordinate pairs. Betweenness
includes both endpoints. Congruence means equality of the two
segment readings. The geometric axioms use only equality of readings.
In both convex domains inner Pasch follows by solving the two
interpolation equations. For continuity take a segment from the
initial point to one upper point. The parameters that still precede
every upper point form a closed subset of the unit interval. Its
largest member gives the cut. If there are no upper points the
initial point itself works.

[EuclideanModel](Chapter02/EuclideanModel.lean) uses squared distance.
Dilation about A taking D to T sends the segment BC to a segment
through T, proving A10. [KleinDisk](Chapter02/KleinDisk.lean) uses
the normalized product (1 − x·y) / (s(x)s(y)), with
s(x) = √(1 − x·x). Construct a segment of prescribed reading by
continuing the ray to the boundary and applying the intermediate
value theorem after clearing the positive denominator. In both
models the bisector of two distinct points is an affine line.

[ParallelPostulate](Chapter02/ParallelPostulate.lean) proves the
disk five-segment axiom. When B lies between A and C and differs
from A, the normalized vector of B is a nonnegative combination
of those of A and C with positive coefficient of C. The readings
AB and BC uniquely determine the coefficients. Pairing with D
then determines CD from AD and BD. Finally choose the two diagonal
rays from the origin through (1/2, ±1/2). Both rays in the disk
have first coordinate below 3/4, as does any segment joining them.
The point (3/4, 0) satisfies the premises of A10 and cannot lie
on such a segment.

## Chapter 3

**Sequences and series.** Slot `n : ℕ` has book rank `n+1`, cast to a
real by `rank`. Thus the odd ranks are the even slots. A prefix of
length `n` uses `Finset.range n`; `p116_l06` includes both endpoints.
`sums` specifies the limit of the ordered prefixes and `conv` asks for
its existence. Absolute convergence, or nonnegativity, licenses the
bridge to `Summable`; the alternating witness for §3.2 Exercise 6(b)
uses ordered convergence instead. `lower` and `upper` use `EReal` to
retain unbounded partial limits. Escape in magnitude does not imply a
single signed limit.

**Constructions.** `p124_l67` evaluates finite quotients from the
bottom. A positive proper rational needs an initial zero; later
quotients are positive, with the terminal ambiguity removed. The
convergent recurrences use an auxiliary zeroth numerator and denominator.
The all-ones error alternates about the printed comparison after scaling.
The golden ratio’s quadratic equation excludes the Chapter 2 Liouville
criterion. Euler approximants, factorial sums, improved errors, Newton
iteration and the power sums have explicit error or coefficient formulas.

**Functions and bases.** `approach E a` deletes `a`; `accum` requires
that filter to be proper. A base uses `FilterBasis` with `NeBot` where
nonempty tests are necessary. Signed ends use `atTop` and `atBot`;
`infinityBase` is their join, tested by magnitude. Oscillation uses
the extended diameter of an image. Cofinal and coinitial tests handle
monotone functions; the deleted endpoint cannot set the limit by a jump.
Rational power cuts are related to `Real.rpow`, the inverse on positive
arguments to `Real.logb`, and the diagrams to precise order, reflection
and sector comparisons.

**Asymptotics and problems.** Multipliers are eventual equalities with
vanishing, bounded or unit-limit coefficients. At accumulating zeros
quotients alone need not characterize equivalence. Series expansions
record the radius restriction and the next omitted degree. The sine
series problem includes negative exponents by finite differences. For
the harmonic constant, two corrected sequences bound the displayed
decimal prefix. An infinite product requires a finite **nonzero** ordered
prefix limit. The odd exponents in Exercise 9(a) give a Lambert series;
the cosine product has limit `sinc`, even where that limit is zero.
Gauss’ criterion uses the consecutive-term denominator from 10(c);
the literal mixed denominator in 10(b) has a separate obstruction.
Exercise 11 keeps the extended limsup and gives a positive sequence
attaining the lower bound.

## Chapter 4

**Neighborhoods and domains.** A real formula represents a map only on
its indicated domain. At a member use `ContinuousWithinAt`; for the
undeleted limit use `𝓝[E] a`. The literal open intervals of §2.2 give
the same test by `p171_l72`. The deleted base `Chapter03.approach`
is used for comparison at an accumulation point, not to exclude
isolated members. `C(E)` uses the subtype as source. Global predicates
factor through restriction to E; a local predicate factors through
eventual equality. The point oscillation is `oscillationWithin`, the
right limit of the §3.2 widths, including infinity. On a missing side
the filter is bottom; only a side with `NeBot` can witness a mismatch.

**Examples and proofs.** The Riemann function uses `Rat.den` after
reduction and zero on irrationals. Changing a single value is distinguished
from continuity of a replacement throughout E. Bisection keeps an exact
midpoint root forever; index zero denotes the input interval. Oscillatory
sequences use positive `Chapter03.rank`. A monotone map may be weakly
ordered; strict order or an actual inverse is required for injectivity.
The decreasing case reflects the gaps. The inverse trigonometric branches
use the indicated closed or open restrictions, with arccotangent in
`(0,π)`. The commuting pair in Exercise 4(c) acts on an open interval;
the question does not require a closed one. Chord lengths are positive.

**Modulus and approximation.** Exercise 8 uses a strict distance cutoff,
an extended nonnegative supremum, and the separate right-limit value
at zero. Exercises 9–13 use real suprema of bounded errors on inhabited
sets. `exactClass n` means `degree = n` (the zero polynomial has degree
bottom); `polyClass n` means `degree ≤ n`. Existence uses the
finite-dimensional restriction image with its uniform norm, not continuity
of the bounded target. Alternating comparisons use interpolation and
the signs of the nodal denominators. For necessity, separate successive
blocks of extreme errors by roots and perturb in the resulting polynomial
direction. The alternation test treats both degree conventions and uses
`a < b` for distinct nodes. Exercise 12(b) gives the four Cartesian graph
sets. Monic minimax scales `T n` by the reciprocal of `2^(n−1)`.

**Germs and ideals.** Representatives may be extended arbitrarily outside
a neighborhood. Continuous germs require continuity on some neighborhood,
not merely at the center. Division is taken only where the denominator
is nonzero near the center, as in Theorem 1. Ideals are absorbing
additive subgroups, not necessarily unital subrings, and maximal ideals
are proper. Interval evaluation kernels need no extra closedness hypothesis.

## Chapter 5

**Differentiation.** For a real domain `E` use `HasDerivWithinAt` and
the deleted `Chapter03.approach E a` for the slope limit. Require
accumulation for uniqueness. The derivative is the coefficient; the
differential is the continuous linear map taking a step to its linear
part. Translate the domain with the base point when the variable is the
step: the error limit is at step zero, not at the original point.
For motion the time parameter is real even when the range is a vector
space. The tent series starts at scale one. On a cell of mesh `4⁻ⁿ`
the endpoints and midpoint isolate exactly the term at scale `n`.

**Rules and local regularity.** A branch inverse has a specified interval
and a nonzero forward derivative where the inverse rule is used. The two
real inverse cosh branches have opposite rates at `x > 1`, not on the
negative ray; the inverse coth rate on `|x| > 1` is negative. Table 5.1
points back to the derivative proofs. A derivative of order zero denotes
the original function. For the one-sided flat extension compare derivatives
on open rays and take limits at the join. Pointwise differentiability of
the last order is distinguished from `ContDiffOn`. Taylor terms are
defined without asserting their series sums to the function. For example,
the flat germ has zero Taylor series but positive nearby values.

**Examples 5.2.24 and 27.** In (5.44) the index counts derivatives of
the second factor. Relative derivatives are unique on the common set.
Differentiate the sum and combine adjacent terms by Pascal's identity,
as on printed page 208. The proof requires existence of the last
derivative. For arctangent the quadratic second factor leaves at most
three terms. The recurrence uses n+1 for the positive order n of
printed page 209. The same indexing in Exercises 3 and 5(b) includes
the first derivative. In 5(b) only the last difference quotient uses
continuity of the highest derivative of the factor.

**Exercise 5.2.7.** Use positions, velocities and accelerations in a
real inner product space, in particular Euclidean three-space. The
displacement in (5.2) points toward the other body. Noncollision makes
differentiation of the separation legitimate. The proof of (c) removes
self-interactions from each force and counts potentials only for i < j.

**Example 5.3.10.** The intermediate point in (5.73) can change with
the truncation order. First bound (1+ξ)^(a−1) on the fixed closed
segment. The resulting majorant has a step multiplier tending to |x|.
The exterior ratio argument excludes all nonnegative integer exponents,
including zero.

**Prescribing derivatives.** The assertion on printed page 223 does
not come with a construction. The supplied proof cuts off the monomial
of degree n outside a small interval. Rescaling makes each derivative
of lower order uniformly at most 2^(−n) without changing its derivatives
at zero. The bounds permit termwise differentiation at each order.
Derivatives (n!)² give the example with zero radius.

**Examples 5.3.18–19.** Expand the derivative of arcsine by the
binomial formula with argument −x², as on printed page 229. The even
powers in the intermediate display require (1−x²)^(−1/2). The proof
recovers both double-factorial expressions, then cancels the linear
terms in Example 19 and takes the ratio of the cubic coefficients.

**Derivative bounds.** Exercise 5.3.6(c) uses order `n + 1` on (−1,1)
with |f| ≤ 1. A sufficiently large |f′(0)| forces alternating signs at
n + 1 ordered points. Darboux gives n distinct zeros, one in each gap,
without assuming continuity of the highest derivative. Exercise 5.3.9
keeps the interval length hypothesis in the finite case. The quadratic
on [0,2] attains the finite bound. On the whole line, sliding averages
of the primitive of a tent approach the sharp bound in the class C².

**Lagrange point.** In Exercise 5.3.10 on printed page 231 the
displayed derivative of order m and power m refer to the remainder
after degree m−1. Equation (5.50) calls it r_(m−1), although the
exercise labels it r_m. The Lean proof sets m = n+1, compares the
display with the Peano expansion through order m+1 and divides by
the slope of the m-th derivative. The limit 1/(m+1) holds for every
choice of the indicated intermediate point.

**Hermite interpolation.** The solution of Exercise 5.3.11(d) uses a
multiset to repeat each node according to its multiplicity, as in part
(c). With m conditions the polynomial has degree less than m. This
includes zero data and cases where the leading coefficient vanishes.
The zero-data case is checked in `hermiteZeroData`. The construction
adds one derivative condition at a time. For the
remainder, subtract a multiple of the nodal product so the error also
vanishes at the evaluation point, then apply part (c). The witness lies
strictly inside the smallest interval containing the nodes and evaluation
point unless they all coincide. In that case the error is zero. A node repeated
r times contributes r identical factors. The proof checks the Taylor
sum and the Lagrange polynomial separately in the two special cases.

**Finite differences.** In Exercise 5.3.14 the sums of negative and
positive steps are the smallest and largest subset sums. Adding them
to the base point gives the closed hull. A nonempty list of nonzero
steps gives a witness in its interior. The absolute estimate takes
any upper bound on the oscillation there. This also covers the finite
supremum without assuming it is attained. For equal steps, apply the
mean value formula to the Taylor polynomial and estimate the remaining
terms at each shift using Peano's theorem.

**Example 5.4.5.** The supplied proof of `p257_l36` (printed p. 236,
PDF 257:36–43) uses the derivative from the example. For any positive
radius it finds positive points `u` and `v` inside that radius and below
1/4. The derivative is negative at both `u` and `-u` and positive at
both `v` and `-v`, so no deleted one-sided neighborhood has constant sign.

**Inequalities and graphs.** The downward chord convention uses `ConvexOn`;
the strict version needs positive weights and distinct abscissae. Weak
opposite convexities alone do not imply that a graph crosses its tangent.
In `p267_l04_corrected` (printed p. 246, PDF 267:4–6) continuity
restores the center on each side while the derivative comparison
still uses only the open interval. The endpoint secant bounds
give opposite closed half-planes. Under strict convexity and
concavity the secant inequalities are strict, so crossing follows
without assuming continuity of the derivative at the center.
The tests after Definition 3 (`p267_l07`, printed p. 246, PDF 267:7–15)
use weak signs for that same weak definition. Necessity needs the second
derivative only at the join. Sufficiency assumes twice differentiability
on a neighborhood, but imposes no sign at the join.
For §5.4 Exercise 4(a–c) (printed p. 260, PDF 281:29–36),
`p281_l29` constructs the periodic graphs as unions of parametrized
arcs. The parameter u is the angle from the center of a period.
The first graph uses x = 2k + u/π − 1/4 with |u| < π/2. The plotted
height tends to −π/2 at the omitted endpoints. Put t = −log(cos u).
The second derivative has the sign opposite to
F(t) = t² + log² 2 − 2t + 2t exp(−2t). Its derivative has the sign
of G(t) = (t − 1) exp(2t) + 1 − 2t. Strict convexity shows that G
has just one positive zero. The signs of F at 0, 1 and 2 then locate
its two roots. The inverse parameter u = arccos(exp(−t)) gives their
positions on the right half. Reflection gives the left half.
The second graph uses x = π/2 + u + 2πk with |u| ≤ π/3. Its height
is zero at the endpoints and π/3 at the center. Its slope decreases
from positive infinity to negative infinity.

In part (c), `realCubeRoot` subtracts the cube roots of the positive
and negative parts. Cubing is strictly increasing, so the sign changes
of the derivative of the radicand determine the turning points.
The secants at −3 have cubes x/(x+3), while those at 0 have cubes
(x+3)²/x². The first point is a cusp and the second a crossing.
For the additive asymptote, the quotient R of the height by x tends
to 1 at either end. The difference from x equals
(6 + 9/x)/(R² + R + 1), which tends to 2.

For §5.4 Exercise 8(b) (printed p. 261, PDF 282:42–51), the finite
domain accompanies each transform. On [0,1], raising the value of the
zero function at zero to one leaves its transform equal to max(0,t)
for all real t by approach from the right. The second transform is
zero at zero. The supplied correction recovers the original function
on its own interval under lower semicontinuity there. At an interior
point, the right derivative lies above every left secant slope and
below every right secant slope. Its line of support attains the second
supremum. At an included endpoint, a strict gap would persist along
a segment towards an interior point by convexity of the second
transform and lower semicontinuity of the first function.
In Exercise 5.4.1 weights sum to one, order zero is geometric, and a zero
entry gives the limiting zero extension for negative orders. The two
same-sign order comparisons meet at the geometric limit. Equality of all
positive inputs defeats the literal strict claim. For asymptotes distinguish
a line or polynomial with vanishing additive error from a ratio tending
to one. For curves speed is the norm of velocity, not its square; curvature
and a finite osculating circle have different nondegeneracy requirements.

For §5.4 Exercise 9(g) (printed p. 263, PDF 284:17–20),
`exercise_5_4_9_g` uses the usual frictionless model with constant
downward acceleration g > 0, no air resistance and no impulse at
separation. The normal reaction per unit mass is λ(1,2y). The velocity
is tangent while on the ice, so the normal force does no work.
Combining the speed squared 2g(1−y) with x′ = −2y y′ gives
(1+4y²)y′² = 2g(1−y). With u = √(1−y), time has positive derivative
2√(1+4y²)/√(2g), including at the initial state. An integral of this
rate supplies the time parameter. Its derivative is the only use
of the fundamental theorem of calculus. `Iceberg.ContactMotion`
checks the parametrized position, velocity, acceleration and energy
identities directly. The contact equations extend beyond the physical
arc only to check the sign of the reaction.

In `Iceberg.Departure`, λ has the sign of 4y³ + 3y − 2.
Call the unique zero h and set w = √(gh). With t measured from
detachment the second arc is x = 1−h²+2hwt, y = h−wt−gt²/2.
Its signed clearance x+y²−1 equals gwt³+g²t⁴/4. This prevents
recontact before the first ground time (√3−1)w/g.

**Complex analysis.** `ℂ` carries its Euclidean norm. Use `arg` in
`(−π,π]` for the principal angle and all integral lifts for the argument
set of a nonzero point. Root branches use `0 ≤ k < n`; the zero fiber is
separate. `p288_l39` is convergence of ordered prefixes, `p289_l12`
summability of norms. The mixed boundary example starts at exponent one:
at −1 it converges only in order. In the reciprocal-square example a
zero coefficient fills index zero. The radius is extended nonnegative;
equality with the radius does not decide convergence. Complex differentiability
is over `ℂ`, not just coordinatewise real differentiability. For polynomials
remove repeated factors by division by the gcd with the derivative, then
normalize the leading coefficient. Example 17 is checked after clearing
denominators away from the real pole; the corrected successive linear-pole
coefficients are `1, −1, 2`.

**Models and numerical exercises.** Rate equations are hypotheses of the
physical models. Differentiate their proposed solutions and retain the
initial data. A harmonic phase needs both initial coordinates; the
principal arcsine alone can lose the sign of the velocity. In the spring
energy the potential coefficient is stiffness, not mass. A growing mode
does not force every trajectory to escape.

For §5.6 Exercise 1(d) (printed p. 302, PDF 323:26–27),
`exercise_5_6_1_d` takes the low-altitude circular orbit from §5.1,
printed p. 185, PDF 206:21–26. The rounded radius of 6400 km and
acceleration of 10 m/s² give 8000 m/s. As in part (b), use the
ideal equation (5.139) from rest with no allowance for losses.
The liquid exhaust speed is 3000 m/s. With 4184 J per kilocalorie,
the fuel conversion fraction is 225/523. Substituting the required
fuel ratio gives 1600/(523(exp(8/3)−1)). Since the cube of exp(8/3)
is e⁸, rational bounds on e give the stated percentage interval.

For §5.6 Exercise 7(c) (printed p. 305, PDF 326:36–37), the
instruction to compare with §5.5 Problem 8 suggests reversing the
construction in part (b). The following converse proof is supplied
here. The planar motion w is defined for all real times, avoids
collisions and satisfies the attractive force law with constant μ > 0.
If r = |w| stays bounded, twice the specific energy E = |v|² − 2μ/r
is negative. Otherwise the radial scalar product has derivative
E + μ/r bounded away from zero, yet its square is at most Er² + 2μr.

For κ = √(−E), integrate v/(2w) and exponentiate to continue one
square root z of w. With phase rate κ/(2r), the pair z and
q = v·conj(z)/κ rotates harmonically. The phase covers the whole line.
Writing a and b for its initial position and velocity in this phase,
the second focus of the squared orbit is a² + b². Problem 8(c) of
§5.5 converts the sum of distances for the centered ellipse to the
sum for the squared orbit. To prove coverage, recover cosine and
sine from the two planar determinants with a and b. Parallel a and
b would force a collision. Coincident foci allow the circular case.

The unrestricted reading remains open. The solution w = (1 + iu)²
at physical time u + u³/3 has μ = 2 and radius 1 + u². This parabola
avoids collisions but escapes every bounded region.

For §5.6 Exercise 7(d), 1,000 simultaneous equal steps of the scalar
Euler recurrence from one give the following approximate values:

| x | −1 | 1 | 2 |
|---|---:|---:|---:|
| `(1+x/1000)^1000` | 0.3676954 | 2.7169239 | 7.3743124 |

For the planar experiment start at `z = 1, v = i`, take `h = 0.01`,
and use **old** values on both right-hand sides of
`(z,v) ↦ (z+hv, v−hz/‖z‖³)`. The computed path turns counterclockwise,
drifts outward and falls behind the exact circular motion.

| Step | Re z | Im z | Radius |
|---:|---:|---:|---:|
| 157 | 0.00772 | 1.01607 | 1.01610 |
| 314 | −1.05664 | 0.08746 | 1.06025 |
| 628 | 0.97521 | −0.55307 | 1.12112 |
| 1,256 | −0.21297 | −1.20902 | 1.22764 |
| 2,500 | 1.18674 | 0.63155 | 1.34433 |

These are finite numerical observations, not a convergence or stability
theorem. The first-step radius increase is a separate exact statement.

**Primitives.** A primitive on `S` has the specified relative derivative
at every member, including any included endpoints. The indefinite
integral is a family. Differences are constant on each interval, with
independent constants on disconnected components; second primitives
differ by an affine function. The two reciprocal arccotangent branches
illustrate the distinction. Substitution needs a map into the primitive
domain, not a global inverse. In a reverse substitution specify the chart,
orientation, radical sign and excluded poles. Rational identities and
the claim that a whole family reduces to rational functions are recorded
separately. Use `li(exp x)` for the comparison with `Ei(x)` modulo constants.
Exercise 8(d) on PDF 350 has `cos(2y)`, not `cos² y`.

For (5.173) (printed p. 314, PDF 335:35–81), `p335_l35` works
over the reals as in the reference to (5.135). The printed product
of monic factors is the normalized denominator. Keep the leading
coefficient of Q in the factorization and multiply P by its inverse
before applying (5.135). The monic irreducibles are indexed by the
polynomials themselves, so repeated factors occur once with their
full multiplicity m. In the cleared numerator, the index j from 0
to m−1 means the power m−j in the displayed denominator.

The supplied proof uses the real factor degrees from §5.5 to
identify the two cases in the common sum. The numerator coefficients
are exactly the constant term and, in the quadratic case, the
coefficient of x. The remainder degree bound recovers P divided by
Q as polynomial part. The cleared identity implies equality wherever
Q is nonzero. Conversely the complement of its finite root set is
infinite, so any such identity gives the same cleared polynomial
and the uniqueness result at PDF 305:38–51 applies.

For Proposition 2 (printed p. 316, PDF 337:6–11), the common
denominator is specified before canceling any factors. In
`proposition_5_7_2`, D is the product of the distinct monic
irreducibles of Q with every exponent lowered by one. It divides
Q. Thus D cannot vanish anywhere the original quotient is defined.

The proof integrates the polynomial part as in Example 3. For
linear powers, (5.174) gives either a logarithm or a denominator
power one lower. For quadratic powers the translation in (5.175)
produces a positive squared radius and separates the odd numerator.
Induction using (5.177) and (5.178) leaves rational terms of at most
the lowered power and an arctangent. The proof places each rational
term over D before adding. `RealFractions.LogArctan` records only
finite real linear combinations of the two indicated functions,
with nonzero logarithm arguments on the domain and positive scale
in each arctangent. Proposition 1 gives the separate constant on
any interval in the domain, including at included endpoints.

**Inverting an elliptic integral.** At PDF 345:51–58 (printed p. 324)
Zorich compares the relation to sine and its arcsine integral.
He gives no proof and specifies no normal form for the elliptic
function. The supplied proof of `p345_l51` uses the cubic case
of (5.184) over ℂ. For each pair of independent periods let y be
the Weierstrass function. Mathlib provides its meromorphicity,
periods, and differential equation y′² = 4y³ − g₂y − g₃. To see
that regular points exist, remove the zero lattice term from y′.
The remainder is analytic at zero, so z³y′ tends to −2 and the
derivative is nonzero throughout a punctured neighborhood.

At each regular z invert y locally to get F. Put B(w) = y′(F(w)).
The differential equation gives B(w)² = 4w³ − g₂w − g₃. Thus B
selects an analytic square root and F′(w) = 1/B(w). This makes
F the primitive with F(y(z)) = z. The two inverse identities hold
on neighborhoods, and the original meromorphic y extends the
inverse of F to the whole plane. The same construction for sine
uses y′² = 1 − y² and the primitive on the central real branch
is arcsine by `p330_l30`. The comparison concerns the first kind.
It makes no global single-valued choice of the primitive.

For §5.7 Exercise 1(c) (printed p. 325, PDF 346:39–42), put
D = Q₁ = gcd(Q,Q′), q = Q/D and L = qD′/D. Part (b) gives the
exact division for L. If f² divides q for a nonunit f, the largest
power of f dividing D could be increased by one, since this higher
power divides both Q and Q′. Thus q is squarefree.

The supplied proof uses the coefficients of the cleared polynomial
P = A′q − AL + pD. Take A and p of degrees strictly below those of
D and q respectively. The zero polynomial is allowed throughout.
In the homogeneous equation reduce A/D to a/b. Then b² divides
q(a′b − ab′). For squarefree q this implies b divides a′b − ab′.
Indeed, if qW = b²h then q divides (bh)², hence divides bh.
Coprimality forces b to divide b′, so b is constant. Properness
therefore forces A and then p to vanish. The coefficient spaces
have dimensions deg D + deg q and deg Q, which are equal. Thus
the linear equations have a unique solution. Choosing its inverse
as a linear equivalence specifies all the unknown coefficients
without choosing roots, over any field of characteristic zero.

For §5.7 Exercise 1(a) (printed pp. 324–325, PDF 345:60–346:26),
`exercise_5_7_1_a_corrected` substitutes the coefficients from (c)
into (b) and uses the continuous primitive from PDF 327:36–46 for
the residual fraction. This proves (5.191) on each interval without
poles, including one-sided derivatives at included endpoints.
The printed final clause fails for p = 0 as the example 1/x² shows.

Here transcendence means that the primitive F satisfies no nontrivial
polynomial equation in x and F(x) on a nonempty open set without poles.
For p ≠ 0 the supplied proof supposes a relation of degree n + 1
with leading polynomial B and next coefficient A. Differentiate,
multiply by B, subtract B′ times the relation and clear q. This
reduces the degree. By induction the new leading coefficient
q(A′B − AB′) + (n + 1)pB² vanishes. The same divisibility argument
as in (c) makes A/B a polynomial, forcing q to divide p. This
contradicts properness. For degree zero, a polynomial vanishing
on the open set has infinitely many roots and is zero.

For §5.7 Exercise 3(d) (printed p. 326, PDF 347:24–42), let H be
the radicand. Grouping even and odd powers gives a quotient
(A + B√H)/(U + V√H). If H is nowhere positive, √H vanishes on
the real domain. If U² − HV² vanishes identically and the original
denominator is nonzero, U = V√H there and one obtains the rational
quotient (AV + BU)/(2UV). Otherwise conjugation separates a rational
part and a rational coefficient of 1/√H. Formula (5.173) decomposes
that coefficient.

The same a occurs in both quadratics in the third family. For
a general irreducible pole g(x) = x² + px + q, choose r with
H(r) > 0 and set s = √(H(r)g(r)), t = s/(x − r). Then t²H(r + s/t)
has leading coefficient H(r), and t²g(r + s/t)/g(r) is monic
with constant H(r). Repeated polynomial division supplies the
affine numerators for the successive powers of this new pole.

The reduction cuts at r and at roots of H and of the nonzero
conjugate product when needed. Each remaining interval has a
fixed sign for t, so the square root introduces |t|. The theorem
`RadicalIntegral.Reduced.integrate` recovers actual primitives from
primitives of the three printed families, using Proposition 2 for
the rational terms and the chain rule for each change of variables.

For §5.7 Exercise 4(b) (printed p. 326, PDF 347:53–56) the
exercise gives three sufficient conditions and mentions Chebyshev’s
converse in parentheses. The supplied proof of sufficiency uses the
positive real branch t > 0, a+bt > 0 of the powers in (5.194).
The following substitutions use n equal to the denominator of the
indicated exponent.

| Integer | Denominator of | xⁿ | Inverse t |
|---|---|---|---|
| p | q | t | xⁿ |
| q | p | a+bt | (xⁿ−a)/b |
| p+q | p | (a+bt)/t | a/(xⁿ−b) |

In the last row write the integrand as ((a+bt)/t)^p t^(p+q).
For b = 0 and a = 0 the proof treats the resulting single powers
separately before using the table. In every case the derivative
of x is nonzero and rational in x. Dividing by it gives a rational
differential whose denominator is nonzero on the image. Proposition
2 supplies the polynomial quotient, logarithms and arctangents.
The chain rule verifies their composition with x.

The linked obstruction uses a = 1, b = 0, p = q = 1/3. The original
remains open because the unrestricted necessity remark fails.
The deep converse for nondegenerate data is outside the supplied proof.

For §5.7 Exercise 5(c) (printed p. 327, PDF 348:4–9) the scan
shows (γt+1)² as the denominator. The example x⁴+1 with
x=t/(t+1) already detects the wrong pole order for one chart.
The stronger `p348_l04_obstruction` uses x⁴+x. On a nonaffine
chart, clearing denominators gives a polynomial identity extending
to t=−1/γ. Its left side is the fourth power of a nonzero
numerator there and its right side is zero. On an affine chart
evenness eliminates the cubic term, forcing the translation to
vanish. The linear term then forces the scale to vanish.

The supplied corrected reduction uses a real irreducible factor
of degree one or two. In the first case the remaining cubic has
a real root. Thus two real quadratic factors are available. Write
their monic parts as (x−a)²+c and (x−b)²+d. A zero c or d gives
a repeated real linear factor. Otherwise equal centers require
only translation. For h=b−a ≠ 0 put s=(h²−c+d)/(2h). When
s²+c > 0 take α,β = a+s ± √(s²+c). The two equations

(α−a)(β−a)+c = 0,  (α−b)(β−b)+d = 0

cancel the mixed terms in x=(αt+β)/(t+1). Neither constant term
can vanish because α ≠ β and c,d are nonzero. The common
denominator is (t+1)⁴.

If this construction fails, both c and d are negative. For
the real roots paired as (p,q),(r,s) the discriminant
4h²(s₀²+c), with s₀ the shift above, is the product
(p−r)(q−s)(p−s)(q−r). If all three pairings failed, the
middle pairing (p,r),(q,s) would give p ≠ r and q ≠ s.
The other two nonpositive cross products then sum to the strictly
positive square ((p−r)(q−s))². This contradiction accounts
for changes of pairing and for shared roots.

For §5.7 Exercise 5(d) (printed p. 327, PDF 348:10–22) put
w = γt+1 and x = (αt+β)/w. The chart gives

P(x) = L(t)² H(t) / w⁴,   H(t) = A(1+m t²)(1+n t²),   A = ±1.

In the even case of part (c) absorb the positive square root
of the absolute leading scalar in L. If the quartic is
k(x−r)²((x−b)²+d), use x=t+b. For d ≠ 0 the two factors
under the square root are 1+t²/d and 1, with sign determined
by kd. The multiplier L is √|kd| (t+b−r). For d = 0 the two
factors are 1 and L = √|k| (t+b−r)t, with sign determined by k.

Since √(L²) = |L|, choose σ = ±1 on each branch with σL = |L|.
Both choices work at a zero of L. The second variable of R becomes
σL(t)√H(t)/w². Polynomial induction clears powers of w in
each of the two polynomials separately. Combining the results
introduces only the excluded chart denominator w. Thus on w ≠ 0
the new denominator is nonzero exactly at the original regular
points. The inverse of the chart requires α−γx ≠ 0. The proof
also records dx/dt = (α−βγ)/w² for the subsequent integration.
The radical identities apply on the real domain P(x) ≥ 0.

For §5.7 Exercise 5(i) (printed p. 327, PDF 348:37–46) work on
intervals of the regular real domain, with the radicand positive,
the original denominator nonzero and the linear fraction defined.
Select the signs of L and 1+n t² in part (d). The supplied proof
covers all such parameter values by the four sign choices. The
transformed quotient includes the factor (α−βγ)/w² from dx.

Parts (e)–(h) are applied after inserting H as a polynomial. Write
the denominator as U(t)+√H V(t). If its norm U²−HV² vanishes
identically, then the conjugate vanishes wherever the original
denominator is nonzero. At those points V is nonzero and √H = U/V,
giving a rational differential directly. Otherwise the roots of the
norm and the negatives of those roots form a finite exceptional
set. Outside it the two conjugations are valid. This accounts for
additional possible poles of the separated terms. The formulas
give primitives on each resulting interval.

The rational term uses Proposition 2. For the odd term put u=t²,
leaving a quadratic radical. When m ≠ n take z = √H/(1+n u), so

u = (A−z²)/(n z²−A m),   dz/dt = A(m−n)t / ((1+n u)√H).

The inverse denominator is nonzero on H > 0. Thus the odd differential
O(u)t dt / (D(u)√H) becomes the rational differential
O(u)(1+n u) dz / (D(u) A(m−n)). The derivative identity also
holds at zero without cancelling t. If m=n, positivity forces
A=1 and √H = |1+n u|. Use u itself with the chosen sign. Proposition
2 again supplies a polynomial quotient, logarithms and arctangents,
now composed with the indicated parameter. The only integral left
is an even rational function of t divided by the radical.

For §5.7 Exercise 5(j) (printed p. 327, PDF 348:47–65), the scan
shows √m₁ in all four substitutions. The hypothesis |m₁| > |m₂| > 0
allows m₁ = −2 and m₂ = −1. The supplied proof in
`exercise_5_7_5_j_corrected` uses the same linear, square-root and
reciprocal changes with the signs and scales determined by the
three factors.

Let p > q > r be the decreasing arrangement of 0, m₁, m₂. Put
M = p−r and L = q−r. Write H = A(1+pt²)(1+qt²)(1+rt²).
One factor is 1. On H > 0 the two formulas are

| A | x | k² | t² |
|---:|---|---|---|
| 1 | √M t / √(1+pt²) | (p−q)/M | x²/(M−px²) |
| −1 | √(−(1+rt²)/L) / t | L/M | −1/(Lx²+r) |

In the first row 1+pt² is positive. In the second row 1+rt²
is negative and t cannot vanish. The denominator t retains its
sign on each component. In both rows 0 < k < 1 and, writing
K = (1−x²)(1−k²x²), one gets K > 0 and dx/dt = √M √K / √H.
This identity also covers outer real branches with |x| > 1/k.
The problem asks for the Legendre radical, so no inverse sine is
taken on those branches.

Each rational function of t² is composed with the appropriate
inverse from the last column and divided by √M. Clearing polynomial
denominators inductively preserves the original domain on this
chart. The transformed primitive pulls back by the chain rule.
No identity is asserted at zeros of H or at original poles.

For the reduction after (5.184) (printed pp. 323–324,
PDF 344:107–345:4), the supplied argument uses Exercise 5(a,b).
Choose a real root r of a cubic P. With σ = 1 or −1 write
x = r + σt² and t > 0. The two signs cover all points with
P(x) > 0, because P(r) = 0. The resulting polynomial is
P(x) = t²H(t). Its factor H has leading coefficient σ³ times
the leading coefficient of P and hence degree four. Replacing
the two polynomial arguments by r + σt² and t√H(t) preserves
the denominator test. Multiply the numerator by 2σt to absorb
the derivative. A quartic input takes the identity substitution.
Both cases then use the quartic result below. The reduction
does not prove the preceding assertion of non-elementarity.

For §5.7 Exercise 5(l) (printed p. 327, PDF 348:78–88),
the supplied reduction uses finite linear combinations of
(5.185)–(5.187), with real modulus 0 < k < 1. A multiplier R(z)
denotes R(x²) dx/√P(x), where P(x) = (1−x²)(1−k²x²).
The elementary generators have explicit primitives of the form
x√P(x) times a rational function of x². Each generator carries
a derivative proof and a denominator check. The three other
generators are 1, z and 1/(1+hz). Addition, scalar multiplication
and pointwise equality off the poles are the only combining rules.

The power recurrence in part (k) lowers degree by solving for its
highest power. For poles use T(z) = z(1−z)(1−k²z). Differentiating
x√P(x)/(x²−a)ᵐ gives numerator T′(z)(z−a)−2mT(z) over
(z−a)ᵐ⁺¹√P(x). Expand in z−a. If T(a) ≠ 0 the constant
−2mT(a) lowers orders greater than one. A simple pole then gives
the third kind with h = −1/a. If T(a) = 0, cancel one factor
as in part (k) and use (1−2m)T′(a) ≠ 0. This step also removes
a simple pole. The calculation works over the complex numbers,
so the complex partial fractions of §5.5 handle all irreducible
real quadratics. The resulting multiplier agrees with the real
input at every admissible real squared argument. Real parts of
complex primitives are taken after summation.

Use the sign branches and finite exclusions of part (i).
For distinct nonzero coefficients, sorting with zero as in
part (j) also covers opposite coefficients of equal magnitude.
The chart proof supplies the equality of differentials. For
equal coefficients the sign branch already makes the radical
rational. When a coefficient vanishes write H = A + Bt² and
exclude t = 0. Then u = √H/t gives t² = A/(u²−B) and
du = −A dt/(t²√H), leaving a rational integral. Proposition 2
supplies the rational, logarithmic and arctangent terms.

The printed phrase “one of the canonical forms” is stronger than
the finite combination proved here. No general assertion that a
single form suffices, or that every third-kind parameter can be
taken real, is used or established.

For §5.7 Exercise 9 take rest as the initial condition, measure descent
positively and keep density constant. At `g = 9.81` the 1,000 m drop
takes about 25.060 s with linear drag and 23.532 s with quadratic drag.
The cylinder empties in `5(2+√2)` minutes; constant descent of the
surface instead requires height proportional to radius to the fourth
power. Perfect mixing, equal throughput and a constant source from 9 AM
give approximately 0.124192% at 2 PM. The concentration variable already
uses percentage units.

## Chapter 6

**Tagged limits.** A `Division a b` has `n > 0` cells. Only the strictly
increasing nodes 0 through `n` matter. Cell `i < n` runs from node `i`
to node `i+1`; both endpoints are legal tags, independently of adjacent
choices. `Mesh` takes the largest width. `HasRiemann` quantifies over
all tags below one strict mesh bound; `p354_l23` identifies this test
with the limit along `FineFilter`. `Proper` also requires `a < b`.
`p370_l48` handles reversal and the zero integral at equal endpoints
without requiring a division of a singleton.

**Criterion and values.** Darboux extrema use closed cells. Staircase
integrals use right-closed cells so a cut contributes just once.
`p364_l18` relates the interval-cover test to zero volume. `Regular`
uses continuity relative to the full segment almost everywhere. The
Lebesgue criterion needs boundedness too: changing a function on a null
set need not preserve proper integrability. In `Criterion`, `bridge`
and `unique` identify the tagged value with the interval integral,
not conversely with every Lebesgue integral. The Cantor problems distinguish
a null set, a positive-measure perfect nowhere dense set and a continuous
staircase constant locally off the null set.

**Calculus and estimates.** In Abel summation, slot `i` corresponds to
the book's `i+1`; the initial partial sum is zero. Use the left sample
consistently when estimating the frozen weight. For `0 < p < 1` the
reverse power inequality requires absence of pointwise cancellation.
Primitives retain the relative derivatives of Chapter 5. A generalized
primitive remains continuous at the finitely many derivative exceptions.
In §6.3 Exercise 11 the change of variable need not be globally monotone:
use rational subintervals with fixed derivative sign and a separate
estimate where the derivative vanishes.

**Quadrature.** For `m` distinct nodes, degree is strictly below `m`.
The nodal product is monic, and repeated Rolle gives a point in the open
interval for each evaluation point. Integrate the absolute bound, not
a choice of intermediate points. The midpoint remainder uses a second
derivative. For the π calculation the left rule uses 2,048 subintervals,
the trapezoid rule 16 and Simpson's rule 4, each with absolute error
below 0.001. The Legendre change of angle contributes an extra reciprocal
factor, giving exponent `n+1` rather than `n`.

**Coordinates and motion.** The finite family `Fin n → ℝ` uses the
supremum norm for coordinate convergence. Spatial paths instead take
values in `EuclideanSpace ℝ (Fin 3)`; arc length integrates Euclidean
speed and counts traversal, not just the image. The planar reduction
sets the third velocity component to zero. A continuous path can fill
a cube, whereas the differentiable case has image of empty interior.
For work and energy use signed distance along a track. The unit-mass
orbit equations in `Stability` use derivatives relative to the time
interval. A strict well controls both position and velocity; reversing
the force permits escape after an arbitrarily small kick. Pendulum
stability uses time in units of `√(R/g)`. The descent clock is inverted
only on a moving branch; release is a one-sided limit. The cycloidal
period `4π√(R/g)` is for a nonzero swing, not a least period of rest.

**Improper values.** `EndPoint.infinity` means the infinite end in
the direction of approach. `Local` requires proper integrability on
each nondegenerate truncation. `HasTail` requires a finite limit from
the left at a finite upper endpoint or along `atTop`; `LeftTail` uses
the right-hand filter or `atBot`. At each singularity take independent
limits. Adjacent components share a finite boundary; `MoveCut` and
`MoveAllCuts` transfer convergence and the sum to other regular cuts.
Principal values instead synchronize the deletions or the two radii.
In the pendulum integral use a **difference** of squared half-angle
sines. At amplitude `φ` in `(0,π)` its square root has leading coefficient
`√(sin φ / 2)` against `√(φ−x)`. The printed product diverges at zero.
The error function uses oriented endpoints `−x` and `x`, so is odd.

## Chapter 7

**Euclidean geometry.** `Point m` is `EuclideanSpace ℝ (Fin m)`, not the
function type with its supremum metric. Slot `i` corresponds to coordinate
`i+1`. Dimension one is identified with `ℝ` by isometric evaluation.
The book uses positive dimensions; statements that also work for empty
tuples need no positivity premise. A block is a product of closed
segments, and `Fin m → Bool` indexes its coordinate halves. Diameters
may be infinite; the distance between the two nonempty sets in §7.1.4
is a real infimum. `fixedCrossDistance` places spheres of intrinsic
dimensions `m,n` in translated subspaces of dimensions `m+1,n+1`.
It allows distinct centers. The radii are prescribed and positive;
antipodes force the necessary dimension bound even without a common
center. Orthogonal subspaces through zero give sufficiency.

**Approach and oscillation.** Use the Chapter 3 base filter, with
`NeBot` for a proper base. An open neighborhood itself contains the
point. `𝓝[E] a` tests continuity, while `𝓝[E \ {a}] a` tests a deleted
limit. `cobounded` means escape from balls, not the ordered limit
`atTop` required in §7.2.3 Exercise 1(d). `iterated` requires an inner
limit for all sufficiently close nonzero outer arguments; `flip` swaps
the two orders. Real division by zero gives the specified zero extensions
of the quotients in Examples 2, 3 and 5. In Definition 7 the target
dimension stays fixed at `n`; only the ball radius `r` tends to zero from
above. Oscillation is the extended diameter limit, so Exercise 1(e)
requires no boundedness or continuity assumption.

**Paths and spheres.** Connectedness here means pairwise `JoinedIn`,
not simple connectivity. The empty case is vacuous, whereas Mathlib's
`IsPathConnected` additionally requires a point. Path support is the
image of the parameter interval. The real interval classification
includes rays as in Chapter 2. For a signed quadratic form, `0 < k < m`
ensures both signs occur. On radius `r ≥ 0`, the two scaled axes give
`r²` and `−r²`; on the unit sphere this recovers the displayed values.
The one-dimensional hemisphere is a singleton, but the full unit sphere
in that dimension consists of two points.

## Chapter 8

**Linear maps and derivatives.** `Chapter07.Point m` keeps the Euclidean
norm. `Fin m → ℝ` is used for coefficient arrays and for boxes with the
supremum norm, not as an implicit Euclidean replacement. Slots are
zero-based; a Jacobian has one row per output and one column per input.
The differential on a set requires membership and accumulation at the
base point. A chosen relative derivative is a continuous linear map with
a little-oh error along the set. Its uniqueness is not presumed on a
thin domain. At interior points, coordinate derivatives are line
derivatives on `p447_l32`; existence is separate from their values.

**Higher derivatives.** A word in `p478_l04` acts from the right.
`p479_l63` includes continuity at order zero and existence of every
successive partial through the required order. `smoothWords` obtains
this condition from Fréchet regularity on an open set. `jet` contracts
with a displacement recursively. The scalar chord Taylor formula uses
order `n+1` for a polynomial through degree `n`. The Peano estimate is
uniform in the direction of the displacement. The multi-index proof
uses the additive algebra of multisets to group words: multiplication by
a singleton inserts a letter, permutation invariance identifies the
partial and the multinomial coefficient counts its orderings. The
integral version groups terms inside the integral. `secondModel` uses
half the Hessian quadratic form, with a little-oh remainder of order two.

**Implicit and inverse maps.** `dx` and `dy` restrict the total derivative
to the two input blocks. `localBranch` uses centered product balls, a
solution taking values in the second ball, uniqueness there and the
formula `−(dy F)⁻¹ ∘ dx F` at every solution point. In the alternative
proof, rows can be sampled at distinct intermediate points; a compact
subbox bounds the inverse products before continuity of the branch is
known. Inverse charts state both inverse identities and regularity in
both directions. Rank means the dimension of the derivative range.

In §8.3 Exercise 4(f) (printed p. 450, PDF 470:27–30), put
q = ω²/(2g). The pressure balance of the wet annulus gives
z = L − q(R² − x² − y²) with wall height L. The positive part
gives liquid depth across the whole disk, assigning zero to the
dry region. Volumes are divided by π. When qR² ≤ 2h, conservation
gives wall height h + qR²/2. Otherwise the dry disk has squared
radius R² − √(2R²h/q), giving wall height q√(2R²h/q).
The first case includes rest. The two formulas agree at contact.

For a finite glass the supplied correction assumes gradual spin-up
without splashing. The wall height must be at most the rim height,
the volume cannot increase, and the original volume is retained
unless the liquid reaches the rim. Strict increase of volume with
the wall height forces the lesser of the rim and the retained-volume
height. Both alternatives occur with R = h = 1 and g = ω = 2.
Taking rim heights one and two shows why retaining the entire
volume cannot be inferred from incompressibility alone.

For §8.3 Exercise 4(h) (printed p. 450, PDF 470:35–37), the
stirred ideal liquid admits a tracer on a fixed horizontal circle.
The following supplied model adds hypotheses. Forces are per unit
volume. For a leaf of density σ greater than liquid density ρ,
the downward force from gravity and part (g) is (σ − ρ)g. Add
linear drag −κV for downward speed V. The §5.6 drag calculation
gives limiting speed (σ − ρ)g/κ for the unconstrained fall from
rest. The actual speed before first contact is smaller. To locate
that contact, extend the equation without the floor. Eventually
the speed exceeds half its positive limit, so the mean value
and intermediate value theorems give a first zero of height.

Restart the clock at contact. Assume the liquid near the bottom
rotates with Ω² < ω² while retaining the bulk pressure gradient
ρω²r. In the radial balance keep centripetal acceleration, neglect
other radial inertia and assume linear resistance −ηu for outward
velocity u. Then ηu = −ρ(ω² − Ω²)r. For a leaf entrained by that
flow, the linear rate equation from §5.6 gives exponential approach
to zero radius. Both force laws have explicit solutions. This is
a conditional model and does not derive the slower boundary layer
or entrainment from the ideal flow.

For §8.5 Exercise 2(g) (printed p. 495, PDF 515:104–122), the graph
is C² on its open coordinate domain. `minimizesGraphArea` uses the
consequence of area minimality needed locally. Every smooth vertical
variation of compact support has an area minimum at parameter zero.
Only the integral over its support changes. The area density is
√(1 + fₓ² + fᵧ²), and compactness bounds the derivative in the
parameter uniformly on a closed interval. The supplied proof applies
integration by parts to each flux component and the fundamental lemma
to their divergence. Continuity turns almost everywhere vanishing into
pointwise vanishing. `cartesianHessianEntry` identifies the mixed
partials both here and for the distance calculation in §8.7.

For §8.6.2 Theorem 2 (printed pp. 503–507, PDF 523:14–527:17),
`ConstantRankNormalForm` uses product coordinates with a first block of
length k. The supplied selection argument chooses original output rows
on the derivative range and free input coordinates on its kernel.
These choices make (8.121) invertible at the base point, which suffices
for the local inverse theorem. Constant rank on the neighborhood is used
to prove independence of the remaining variables on a product ball.
The target chart subtracts this graph as in (8.124) and has addition
as inverse on an open cylinder. Equation (8.119) holds throughout the
source chart. The ambient cylinder contains the image. At deficient rank
the image is confined to its zero slice, as recorded at `p526_l81`.

For §8.6.3 Proposition 1(b) (printed pp. 508–509, PDF 528:54–529:40),
`FunctionalDependenceByRank` records two lists of original output
components. Their combined projection is bijective. The graph function
is Cᵖ on an open set of the k selected coordinates. Composing with
their projection gives the functions on the ambient cylinder in
(8.126). A line in a discarded coordinate varies a scalar relation by
its parameter while the selected coordinates stay fixed.

For §8.6.4 Proposition 2 (printed pp. 510–512, PDF 530:4–532:8),
`ElementaryProduct` records a finite composition of the maps in
Definition 3, including the empty composition for the identity. Each
step carries the current domain into the next, and restrictions allow
a common open neighborhood. For the induction step let D be the
differential and v = D⁻¹eⱼ. If vⱼ vanishes, add a nonzero coordinate of
v to slot j by an elementary input shear. This realizes the linear
change of variables allowed in (8.128) without assuming a principal
minor is nonzero. The modified vⱼ is nonzero, so restoring input
coordinate j in (8.129) gives an invertible differential. The inverse
theorem then gives the smaller diffeomorphism used in the induction.
Its inverse composed on the right of the original map leaves just
slot j to change. The order parameter of `definition_8_6_3` includes
∞ as in §8.6.1.

**Morse’s lemma.** For §8.6.5 (printed pp. 513–515, PDF 533:62–535:56),
apply the radial identity first to the translated function and then
to its differential. The resulting symmetric bilinear form B varies
C¹ with the displacement. At the origin it is half the Hessian, since
the second radial average carries the weight t. The printed equality
without this factor remains open as `p534_l19`.

Use the initial linear change of variables to diagonalize B(0), ordering
the negative entries first. For the current form and pivot vector e, the
row B(e, ·) divided by √|B(e, e)| gives (8.134) up to a sign. Subtract
its signed square as in (8.135). The residual kills e and all previous
pivot vectors. At zero all other rows are unchanged, hence the induction
retains nonzero diagonal entries of the required signs. Throughout,
write the coefficient functions in the original displacement variable.
This keeps the successive substitutions composed in the forward
direction. At zero each coordinate has differential equal to its
normalized row. The rows have trivial common kernel, so one application
of Theorem 1 in §8.6 inverts the composite. Translation back gives the
stated neighborhoods and restores the critical value.

**Completing independent functions.** In §8.6 Exercise 4(e)
(printed p. 516, PDF 536:30–42) read the augmented system as the
first k functions followed by φ. Even then equality of the two
ranks at one point allows the counterexample (x,y²). In the
correction, the first k functions have rank k at that point
and the augmented system has rank k on a neighborhood. Following
the hint, the rank theorem’s coordinate completion retains the
given functions and appends m−k free input coordinates. Inverting
that chart gives an identity first block. The last output is
constant along the free coordinates on a product of balls by
(8.122), so fixing those coordinates gives the required C¹
function. The chart argument works in any positive finite
differentiability class.

**Charts and constraints.** `definition_8_7_1` uses an ambient chart onto
the open unit cube cutting out a coordinate slice. Recentering a chart
is affine. Graphs on closed parameter blocks need a boundary convention.
`definition_8_7_2` translates the derivative range to the base point;
velocities themselves are unshifted and use two-sided curve germs.
The Lagrangian is `f − λF`, with λ a fixed linear functional. For the
strict test the auxiliary positive form on the sphere adds the squared
constraint differential to the positive part of the signed quadratic
form. On feasible increments the added term is of smaller order. For
opposite signs, actual feasible curves realize the two tangent vectors.
Normal translation distinguishes a signed leaf from a distance locus;
global noncriticality is stronger than regularity on the level alone.

The printed n-dimensional source of §8.7 Example 8 (printed p. 521,
PDF 541:18–43) permits (x,y) ↦ (x,y²). Its derivative at zero has
rank one. On the upper half-plane the positive square root gives
a right inverse continuous up to zero, so every neighborhood image
contains an open set. Any surface with a missing coordinate has
empty interior by perturbing that coordinate in its chart.

Use k parameters as in (8.136). Rank k cannot increase beyond the
source dimension or decrease near the point by §8.6 Exercise 5.
The rank theorem supplies the graph (8.139) and an ambient shear
which subtracts each omitted component, just as in Example 6.
For the reverse inclusion in the slice, the inverse source chart
produces a parameter for each retained coordinate tuple. This
proves Definition 1 on an open neighborhood inside the given
domain. The repeated superscript k+1 in the printed residuals
fails already for (t,0,t) at t = 1. The third residual must
subtract t, as checked in `repeatedResidualFailure`.

In §8.7 Example 3 (printed pp. 519–520, PDF 539:25–540:14),
`FullRankLinearSurface` writes the ambient dimension as `k+n` for
`n` independent equations. The `k` free coordinates come from a basis
of the restricted coordinate forms on the kernel. This selects the
complement of a nonsingular minor without fixing its position.
`splitTail` expresses the vanishing of the last block in the ambient
coordinate order, as in Appendix F. `NormalizeSliceChart` restricts
the resulting global linear chart to the required unit cube.

In §8.7 Exercise 1(c) (printed p. 539, PDF 559:20–29), the two
displayed inverse maps signify bijections from open parameter domains
onto the same embedded surface. `SmoothChangesOfSurfaceParameters`
uses the set inverse on each domain and treats every positive finite
order of smoothness, including the C¹ case of parts (a) and (b).
Noncriticality means rank k at every parameter. Definition 1 supplies
the common surface coordinates, so the proof needs no continuity
assumption on either set inverse.

For §8.7 Exercise 5(b) (printed p. 541, PDF 561:44–46), a normal line is
parametrized by signed distance along a unit normal. The smoothness
needed for a Hessian is C². In any regular chart, `degenerateDistance`
uses the actual distance, stationarity and the zero determinant of the
matrix in `p515_l51`. In an orthonormal tangent frame, pairing the
second derivative of the parametrization with the chosen normal gives
the symmetric form represented by A. At a critical point the distance
times the distance Hessian is I − tA. The forward implication uses
no division and excludes a degenerate critical point at t = 0. A
nonzero kernel vector for I − tA forces t ≠ 0, so the converse uses
the smooth norm away from its origin.

**Applications.** Positive masses are required for the geometric-chain
maximum. The heat kernel uses positive time and nonzero scale. The fluid
calculations distinguish pressure from head, include density in gravity
per unit volume and separate wet-bottom and dry-core volumes. They do
not model overflow or viscosity. In the determinant exercise the free
index fixes columns. In mechanics, energy confinement at a strict well
and instability at a saddle are separate statements. Zero virtual work
is the mathematical content assigned to the final interpretive question.

## Midterms

`midterm_E_P` uses the examination and its local problem number, with
suffixes for subparts and separate mathematical claims. Each restart
of numbering is independent. References to earlier results use direct
abbreviations, including the repeated convex-hull problem and the final
Legendre-transform calculations. Page labels in this unit are PDF minus 19.

**Numbers and limits.** Lengths are in metres for the two Earth problems.
The first hoop stays concentric; for the raised band the two free segments
are tangent. Quarter-turn copies of a complex logarithmic spiral give the
four pursuit paths up to their common endpoint. The square-root loop has
an explicit residual stopping test. The exponential count includes the
constant term. Graphs use real logarithms only for positive argument and
positive base different from one. The rational angle omits both poles of
its argument; the branch limits are −π/2 on both sides of −1, π/2 and
−π/2 at 1, and −π/4 at either infinity.

**One-variable differentiation.** A selected mean-value point need not
sample every approach. The Taylor argument uses differentiability of the
last derivative at the center rather than its neighborhood continuity.
The endpoint jets belong to the seed before differentiation. At the
summit, the energy law with zero launch speed forces rest, not a path to
the ground. For nonempty finite power means use positive entries on the
negative ray, finite Hölder against a constant on each ray, and the
geometric limit at zero to join them. Convex containment is in the
actual hull, not its closure: project in its span and use the equal
endpoint values.

**Integration and topology.** The integral inequalities pass from finite
weighted sums through tagged limits. Changes of clock are monotone
surjections in either direction, not repeated traversals. The band
stretches uniformly after each centimetre; the arrival estimate brackets
the first whole second. Angles give local charts for a circle and a
product of circles. The finite-support model inherits the ℓ² distance;
continuous functions on a nondegenerate compact segment use the sup
norm. Their reciprocal absolute area has range `[1/(b−a),∞)`.
For entropy the witnesses lie in the finite candidate, with strict mesh.
The minimum is used only after existence. Ball packings bound the
covering number of any bounded Euclidean set with interior, without
measurability of the set. The reciprocal sequence including zero gives
dimension 1/2 in the ordinary real metric.

**Several-variable differentiation.** The matrix exponential correction
is the degree-one term of the recentered noncommutative series.
Relative error uses a nonzero reference value; the exact room bound
includes all product terms. Cyclic derivatives require regular solved
slices at the same point. The implicit quadratic coefficient is recovered
along arbitrary input lines by solving with the same invertible output
block. Rescaling the unit sphere by positive semiaxes gives the ellipsoid;
the limiting contact is independent of the chosen minimizer.

Dual representation requires finite dimension for the general algebraic
claim. Use `xᵀBy`, so the representing row is the covector times `B⁻¹`.
The planar components are distinct slots. Perpendicular velocity gives
zero instantaneous derivative; constancy requires this along the path.
Polar components refer to the orthonormal frame at positive radius.
Phase variables are two Euclidean blocks in `(p,q)` order; the scalar
pairing is the sum of their inner products. For the printed oriented
areas, `ω(w,v)=dH(v)` gives `(Hq,−Hp)` while `ω(v,w)=dH(v)` gives
the Hamilton signs `(−Hq,Hp)` of Problem 9. Momentum inversion is
local at a regular velocity Hessian, with time held fixed in the
partial transform.

## Examination Topics

`topic_1_1_N` and `topic_2_1_N` follow the two numbered lists, not the
chapter numbering. PDF 574–577 correspond to printed pages 555–558.
For a topic that only recalls earlier material, the
[exclusions](coverage/issues.json) entry records the exact span, why
it adds no new claim, and the `dependencies` to look up in the
[manifest](coverage/manifest.json). These links are not declarations.
Their targets can include open originals and separate corrections.
For topics that go beyond earlier statements, the manifest itself gives
the links and the new results, with suffixes for individual clauses.
No review prompt changes the hypotheses of the referenced result.

| List and items | PDF:lines | Where to look |
|---|---|---|
| §1.1, 1–10 | 574:5–34 | Review links: real numbers through local continuity |
| §1.1, 11–29 | 575:3–45 | Review links: global continuity through primitives |
| §2.1, 1–8 | 576:6–25 | Review links: tagged integration and its applications |
| §2.1, 9 | 576:26–28 | `ExaminationTopics/Stieltjes.lean` |
| §2.1, 10 | 576:29–31 | Review links: improper limits and convergence tests |
| §2.1, 11–14 | 576:32–45 | `ExaminationTopics/Topology.lean` |
| §2.1, 15 | 577:3–5 | `ExaminationTopics/Operators.lean` |
| §2.1, 16–23 | 577:6–24 | Review links: differentials through interior extrema |
| §2.1, 24 | 577:25 | `ExaminationTopics/Operators.lean` |
| §2.1, 25–30 | 577:26–35 | Review links: implicit systems through constrained extrema |

**Integration against increments.** On `a < b` keep Chapter 6 tags
and mesh but replace the widths by signed increments of `G`. The
reduction assumes a continuous integrator whose interior derivative
has a proper Riemann extension `g`, and a proper integrand `f`.
The cell mean-value points for `g` need not be the tags for `f`;
their discrepancy costs at most a bound for `|f|` times the weighted
oscillation sum of `g`. A unit jump at `c ∈ (a,b]` is assigned to
exactly one cell, even when `c` is a node. Its action on real smooth
compactly supported tests is the Dirac distribution, not an ordinary
real-valued density.

**Spaces.** Distances on subtypes are inherited. The open neighborhoods
of Chapter 7 form a basis of the neighborhood filter. Relative closedness
is a pullback, not closedness in the ambient space. Use Hausdorff
separation for compact-implies-closed and the intersection of a nonempty
directed family of inhabited compact sets. The metric compactness test
uses `midterm_3_9_grid` with strict radii and internal centers, together
with completeness. Real and complex tuples carry the Euclidean norm;
continuous real functions on a closed segment carry the uniform norm.
Ordinary connectedness and the earlier pairwise path convention have
separate image statements.

**Operators.** For a bare linear map, finiteness means existence of
a nonnegative growth bound, not a totalized supremum of a possibly
unbounded set. For a continuous map in `E →L[𝕜] F`, its operator norm
is the least such bound. The fixed-point result uses a self-map on a
nonempty complete metric space, one factor `0 ≤ K < 1` and iteration
starting at index zero from any point.

## Appendix A

`Zorich.MathematicalAnalysis1.AppendixA` covers PDF 578–586, printed
559–567. Examples and calculations use their local section and number.
The six problems run across sections without restarting. Exclusions
link repeated mathematics to the original IDs and identify narrative,
historical remarks and study advice, including the closing §A.5.2.

**A.1–2.** Tagged disjoint unions distinguish occurrences when counting.
The point approximation uses a bounded object in a metric space with
diameter below the resolution. Its representative is an actual member;
the triangle inequality controls range error from any observer. For
optimization, a preorder expresses preference and a set constrains the
available inputs. The equivalence with a greatest image value does not
postulate that such a choice exists.

**A.3.** Time zero precedes the first doubling. The two discrete
sequences model unrestricted counts up to the capacity fixed by the
one-organism sequence at second 60. Under (A.1), set `x₀` to 1 or 2
and `k` to `log 2` per second. The ODE is a modeling assumption, not
a consequence of observations at integer times alone. Solutions use
`HasDerivAt` on the indicated time segments. For (A.2) the resource
factor reduces the per-capita rate. The absolute rate need not decrease
throughout. The explicit solution stays in `[0,M]`; uniqueness follows
by damping the difference of two solutions and comparing its square.
Cooling damps the signed excess over ambient temperature.

One spatial coordinate is positive downward in free fall. In (A.3)
mass is positive and fixed. Linear drag is `−kv`; interpreting the
second alternative as a power gives `−kv|v|`, opposing either sign of
motion. A force `−k x″` instead changes the effective mass and need
not bound speed. All physical balances are model premises.

**A.4.** The increment in (A.4) is signed. The quotient in (A.5) uses
one base point and a two-sided punctured step. The residual in (A.6)
vanishes at zero, so its little-oh estimate also holds on the full
neighborhood. The descending polynomial array begins with the highest
power. In calculation 5 the expansion, not its final line, gives the
cubic derivative.

Problem 4 uses §5.2 Examples 16–21 for the general derivatives, including
the two missing cells. Use a positive exponential base and the positive
base domains `x > −1` and `x > 0` for shifted and ordinary real powers.
At zero a natural exponent uses the polynomial continuation. A negative
power diverges. For `n < α < n+1`, extend by zero on the right: the jet
through order `n` vanishes, but the next right slope has no finite
limit. No value assigned by totalized differentiation outside its domain
is counted as a rate.

**A.5.** In (A.8–9) the positive order is `n+1`. Each lower derivative
exists locally and the highest is required only at the center. Induction
uses the derivative of the Taylor polynomial and a convex neighborhood
inside the domain of the first derivative. This real-line argument is
distinct from the one-sided statement on PDF 245–246. For (A.10) use
the earlier stronger local tail bound. For (A.11–13) hold the input
fixed and let the order grow; local little-oh alone does not justify
an infinite expansion. Polynomial prefixes converge pointwise. The
cosine denominator is `(2k)!`. In §A.5.1 the three complex series are
absolutely summable, so Problem 6 can pair the even and odd subseries
and then specialize to π.

## Appendix B

`Zorich.MathematicalAnalysis1.AppendixB` covers PDF 587–589, printed
569–571. The sections have no numbered formulas or exercises. Page and
line IDs distinguish the successive claims and the two parts of the
analytical check on PDF 588.

**B.1–2.** `ResidualStep` allows a variable weight; only its value at
the candidate must be nonzero for the converse fixed-point implication.
A set carries the induced metric as a subtype. Quantifying the constant
in the examination's `ContractingWith` test gives the existential
definition, including zero. Use `Function.iterate` with the given start
at index zero. The distance between indices `n < m` is bounded using
`Finset.Ico n m`. The finite majorant is strictly below the tail only
for positive factor and nonzero initial displacement. Halving from one
shows that even then the bound at the limit can be attained. The
closed-interval proof uses Cauchy convergence inside the subtype before
identifying the limit, not an assumption that a fixed point exists.

**B.3.** The bisection rate is an upper bound, not a lower bound on
the error after an exact midpoint hit. The tangent is the graph from
§5.1 Definition 4. Division by the slope represents its intercept only
when the slope is nonzero. On the increasing side of a convex simple
zero, supporting slopes trap the Newton orbit and give a geometric
majorant. A separate mean value estimate uses derivative variation on
the segment to the zero and a lower bound on the slope modulus. For
`e′ ≤ C e²`, the decimal threshold `C e < 10⁻ᵏ` implies `C e′ < 10⁻²ᵏ`.
This is scaled absolute accuracy, not a promise about printed digits.

For `xᵐ−a`, the corrected step adds `a/x^(m−1)` inside the parentheses.
The algebraic identity allows every positive natural degree with
nonzero denominator, including degree one at zero. The convergence
argument uses a positive radicand and positive initial guess. For √2
use the positive orbit from Chapter 1 and its exact squared-error
recurrence. The comparison on `[0,2]` is between guaranteed errors.
The cubic two-cycle stays inside `[−1,1]` with strictly positive slopes
throughout, so its failure is not caused by division by zero.

`FrozenStep` keeps the initial nonzero derivative in the denominator.
Continuity of the derivative at the center gives a uniform bound on a
small closed interval. Invariance must be checked independently. The
example `x+x²` at one shows why invariance of an open interval alone
does not suffice. On a closed invariant interval, project the restricted
orbit back to the real line to recover convergence of the actual update.

## Appendix C

`Zorich.MathematicalAnalysis1.AppendixC` covers PDF 590–592, printed
573–575. The three problems are numbered across sections. For example,
`problem_c_2_2_a` is §C.2, Problem 2(a). The slope parameter is `p` or `t`.

**C.1.** `YoungDual` is the domain-value pair from §5.4 Exercise 8.
Start with a nonempty set of abscissae. Its dual domain consists of
the slopes with a bounded-above family of real gaps. Use the real `sSup`
only on that domain. The drawing in Problem 1(b) is specified by pairs
of points on `Function.graph` with a common abscissa. The displacement
is signed; its least upper bound need not be a maximum. The same number
is the least downward shift of the line that puts it below the graph.

**C.2.** An interior maximizer yields (C.3) by Fermat's theorem. For the
converse, use the convex secant inequalities, with a derivative at the
contact point. Strict convexity makes that derivative injective on the
domain of differentiability; it need not reach a limiting slope. The
exponential has finite dual value zero at slope zero but no such tangent.
Its logarithmic formula and (C.6) use strictly positive slopes.

For general real powers take `x ≥ 0` and `Real.HolderConjugate α β`,
equivalently `1 < α` and reciprocal sum one. Solve at `t^(β−1)` for
nonnegative slopes and use the endpoint zero for negative slopes.
Apply (C.2) only after computing the sharp contact to get (C.5), including
both axes. In Problem 2(b) the additive errors at the two ends tend to
zero. Bound the remaining compact segment separately. The answer is
the **closed** slope interval, not the range of the derivative.

**C.3.** The real double transform is compared by `Set.EqOn` on the
original domain. It restores the entire pair for a differentiable strictly
convex function on ℝ, but a missing endpoint of an open ray may reappear.
The smooth double well fails even pointwise. For triple conjugation use
`EReal`: `profile` extends by positive infinity, and `fullDual` permits
the first transform to have no finite slopes. `p592_l17_bridge` proves
agreement with the finite pair on nonempty starting domains. The
order-reversing argument applies even to infinite values.

For Problems 3(c,d) work at interior points. Darboux on small closed
intervals gives an inverse slope branch continuous at the contact.
Differentiate the height identity along this branch for nonzero
curvature. The unprimed dual value does not invert the derivative.
Secants also give the first dual derivative at flat contacts, but the
quartic shows why one cannot always differentiate again. For the third
derivative the chain rule contributes the extra reciprocal factor.
In Problem 3(e) the lower envelope is the negative quartic conjugate at
the opposite argument. The contact parameterization covers all x, and
the proof of tangency at zero does not differentiate a cube root at zero.

**C.4.** The scalar differential is the continuous linear map of §5.1.
In a real normed space an attained interior maximum for a continuous
functional identifies that functional with the Fréchet derivative.
For (C.9) use the real inner product with the slope vector first. The
evaluation version takes the algebraic `Module.Dual ℝ X`, not just its
continuous part. The finite domain is a subset of that dual. No choice of
coordinates, finite-dimensionality, completeness or surjectivity of the
map from vectors to functionals is needed.

## Appendix D

`Zorich.MathematicalAnalysis1.AppendixD` covers PDF 593–597, printed
577–581. Problem numbers run across §§D.1–7. The first index in
`problem_d_6_6_c_corrected` denotes the section, the next the problem.

**D.1–2.** Use `bernoulli : ℕ → ℚ` with B₁ = −1/2, `Polynomial.bernoulli`
and its real evaluation `bernoulliFun`. Positive powers allow exclusion
of zero in the opening sum. The corrected recursion sums earlier indices
`i = n−k`, using binomial symmetry. Alternate the even signs from B₂.
Index zero would meet the pole of zeta; at index one the convention
matters. The stated zeta identity works from index two.

Clear the denominator before comparing formal power series. A geometric
coefficient bound also gives ordinary complex sums for `‖z‖ < 1/2`,
a neighborhood for Taylor expansion, not a claim about maximal radius.
The removable value is one. Differentiate in the parameter coefficient
by coefficient, so only finite sums are differentiated. The zero mean
fixes the additive constant at each positive degree. For the alternating
double sum, the finite logarithm of the shift differentiates every
monomial of degree at most the cutoff. Apply it to Bₙ₊₁ and expand the
forward differences of the resulting power.

**D.3–5.** Indefinite summation on ℝ requires a value on each integer
orbit. Use zero on `[0,1)` for a particular inverse; the ambiguity is a
periodic function, not just a scalar. Polynomial summation in Problem
3(b) uses Bₙ₊₁/(n+1) instead. Translation by an exponential of D needs
Taylor error tending to zero. The inverse series after integration starts
with order zero, and the series for a sum uses jumps at a and b. Pointwise
convergence and vanishing remainder are separate hypotheses.

`Ladder f m a b` packages the Chapter 6 `JetStep` conditions for every
order below m: `f 0` is the function, `f i` the continuous extension of
the ith derivative, and differentiation is on the open interval. This
avoids requiring a differentiable extension beyond the endpoints.
`W k` divides the real polynomial by k!, `B k` is its constant term and
`PeriodicWeight k` evaluates it on `Int.fract`. The positive order
one-panel identity is proved inductively by differentiating products
and integrating. Translate it to each cell, use equality on the open
cell for integrals (important at order one), then join cells. The
general formula uses `Finset.Ico a b` on ℤ for a ≤ b.

**D.6.** Set m = n+1 for the power xⁿ. For a = 0 the final constant
still cancels. Inclusive sums add the right endpoint; `edge f m` gathers
the first m even-index corrections. The whole-line comparison uses
symmetric exhaustion with decaying boundary contribution. No convergence
of the infinite series of corrections is inferred.

For positive real z and the inverse-square tail, and positive integer n
in the harmonic and log-factorial formulas, the next term bounds the
error strictly at every truncation, including the empty truncation.
`Bracketing` compares the even polynomial with its endpoint by the cosine
series, obtains strictness at the midpoint, then takes limits of signed
increments. Strictness survives by keeping the first increment. Use the
Euler–Mascheroni limit and the normalized Stirling limit to identify the
two constants. The harmonic finite correction is subtracted. For the
inclusive sum of logarithms add both the half-log and the signed fraction
of the next term. Exponentiation retains that fraction.

**D.7.** Match the integration endpoint to the last sample n. The
trapezoids are signed chord areas, with a quantitative small-slope
bound. The sawtooth graph includes the left end of each segment, not the
right. The second periodic primitive starts at 1/12 and is continuous
across integers. Each continuous next primitive is unique: two choices
differ by a constant on the unit interval, their zero means remove it,
and periodicity extends equality to ℝ. In the final comparison `i = s−1`
and the half jump absorbs the B₁ term.

## Appendix E

`Zorich.MathematicalAnalysis1.AppendixE` covers PDF 598–605, printed
583–590. Retain Example 4 and Problems 1 and 2(a–c) as numbered.

**E.1–2.** An oriented increment determines a potential up to a constant.
The potential based at a starts at zero. On the string the left endpoint
is −1. Shrinking mass-to-length ratios diverge at the bead, not values of
a real density. Particle motion uses `Fin n`, constant masses of positive
total, differentiable trajectories and velocities differentiable at the
time in question. For spatial mass use a measure, finite positive mass
and an integrable position in a complete real normed space.

Keep the Chapter 6 mesh filter on a < b. Cell i has nodes i and i+1
and an independent closed-cell tag. Pair a vector tag value with a
vector increment by a continuous real bilinear map. Real multiplication
recovers `topic_2_1_9`; scalar action with identity integrator recovers
`p360_l18`. For Problem 1 the integrand and product spaces are finite
dimensional, with arbitrary real norms. The integrator may take values in
any real normed space and has a continuous derivative relative to the
closed interval. This includes complex multiplication over ℝ. Apply the
finite increment bound after subtracting the tangent at the tag; the
scalar mean-value sample does not generalize to vectors.

**E.3–4.** H is right-continuous with H(0) = 1. The active cell contains
zero in its left-open, right-closed part. Its contribution is the tag
value, not the right-node value. The common-discontinuity argument is
for real factors and compares retaggings of one inserted cell. Whole-line
integration against H has the stated value on every truncation straddling
zero. In (E.4) δ dx denotes this action. The left slope diverges, but
the right slope is zero; (E.5) is asserted only distributionally in E.8.

**E.5.** `p602_l36` uses globally smooth tests supported compactly inside
(a,b). Extend the density by zero and use the proper-integral bridge
before taking whole-line pairings. The symmetric averages in Problem 2
use positive radii and continuity on an integrable neighborhood. At a
relative endpoint where zero extension breaks continuity, recovery from
the action instead uses shrinking tests centered just inside the interval.
The intended pulse on [−r,r] has mass one. Approximate in L¹ by normalizing
a smooth bump with outer radius r and plateau radius r/(1+η/4), for
error less than η. Part (c) reflects the kernel; no symmetry is required.

**E.6.** `Tests` denotes smooth compactly supported real tests on ℝ.
Keep the algebraic dual separate from Mathlib's continuous distributions;
`asForm` forgets continuity. Regular forms are represented by locally
integrable functions modulo null changes. Tests off zero followed by one
test nonzero at zero rule out a regular representative of δ.

For a continuous linear functional on `C(Icc a b, ℝ)`, embed isometrically
in bounded functions on a discrete copy of the interval. A Hahn–Banach
extension acts on cumulative indicators. The prefix at a is empty and
the first nonempty prefix includes a, so no endpoint mass is lost.
For actual finite measures the same cuts give the cumulative mass and
the tagged sums converge to the measure integral. Compact support of
the law matters for the polynomial-density proof of moment determinacy.

**E.7–8.** Negative precomposition with unit-direction test differentiation
acts on the full algebraic dual and agrees with the continuous distribution
derivative. Integration by parts for compactly supported C¹ densities and
the positive half-line boundary calculation both retain the minus sign.
Iterating gives (−1)ⁿ times the nth test derivative at zero for δ⁽ⁿ⁾.
The final vector space and field share a universe. Evaluation embeds the
space canonically in the algebraic bidual; a basis identifies it with
its dual in finite dimension. In infinite dimension strict rank growth
precludes surjectivity. The strict inclusion of regular forms is a
separate assertion witnessed by δ.

## Appendix F

`Zorich.MathematicalAnalysis1.AppendixF` covers PDF 606–614, printed
591–599. The introduction and numerical reminders point to §8.5 and
Appendix B through the exclusions. Formula IDs ending in `_prime` distinguish
(F.6′) and (F.14′) from their unprimed counterparts.

**F.2.** Count iterates from the initial value at zero. For √2 the
positive Newton recurrence starts at 3/2. Error below 10⁻ᵏ and agreement
of k truncated decimal places are different tests: compare the square
of the scaled integer part to twice the square of the scale. The first
precisions are 0, 2, 5 and 11. For the scalar mean-value estimate the
orbit stays in one convex region; that need not make the whole region
invariant. The diagram in Problem 1 is encoded by successive vertical
and horizontal endpoints, with a free slope in (−1,1) giving approach
on one side, alternation or a single step.

**F.2.1.** Completeness is equivalent to convergence of every Cauchy
sequence in these metrics. The punctured-interval argument includes the
endpoints. A contraction can have different source and target; iteration
uses a self-map on a complete subset with an actual initial point. The
seed matters even for existence: on the empty metric carrier, distance
conditions are vacuous. For (F.7) the integral is oriented and the
derivatives at interval endpoints are within the interval. From the zero
curve the nth exponential approximation uses powers strictly below n.
Lipschitz control in the state alone permits a reciprocal singularity in
time. With continuity in time and a Banach target, choose a symmetric
interval small enough both to keep the curves in a fixed ball and to
make the first Picard step contract in the uniform metric.

**F.3.1–4.** Work over the reals in normed spaces, requiring completeness
only of the dependent space for the construction. Total representatives
on a product are used only near the base point in the supplied domain W.
The vertical derivative differentiates a slice; no total derivative is
presupposed. `Regular` requires the base zero, continuity there of the
map and vertical derivative, existence of that partial nearby, and a
bounded two-sided inverse at the base. Keep the center in the formulas
and freeze that inverse. On one product neighborhood the vertical step
has derivative norm below 1/2. Displacing the center by less than half
the smaller radius sends the closed iteration ball into its interior.
Uniqueness on the large ball identifies all small-radius choices and
gives continuity at the center.

`Branch` records continuity and local equivalence of the equation and
the graph. Recenter the construction to propagate continuity, using
uniqueness to identify the original germ. Total differentiability at the
point gives a remainder small compared with the sum of the two increment
norms. Absorption gives a bound with constant 2a+1 even if the product
a of the inverse and horizontal operator norms is zero. This yields the
derivative −B⁻¹A without assuming the branch differentiable.

**F.3.5–6 and the closing problems.** Continuous partials give the
total derivative and the continuous slope along the graph. Induct on
positive finite orders by differentiating this slope. The second
derivative takes two separate graph directions. The real or complex
scalar calculation uses derivatives over that scalar field, not a real
derivative of a nonholomorphic function. For Problem 5 use raw Fréchet
jets. In ordered-partition composition only the single whole block
contains the unknown jet; every other block is smaller. Solve with the
same vertical inverse, then divide by the factorial for the homogeneous
Taylor term. No convergence of a smooth Taylor series is assumed.

For Problem 6 the matrix has equation rows and dependent-variable
columns. Continuity of the operator is tested entry by entry. The
zero fiber of a linear map is its kernel, with codimension measured
by the quotient. For a regular nonlinear level, project onto the kernel
of the differential and use orthonormal coordinates there, followed by
the original equations. The resulting local diffeomorphism straightens
the level to the slice of §8.7, which is then restricted and rescaled to
the unit cube. Only points on the level need full rank; the origin
condition ensures nonemptiness. This is a surface, not necessarily a
linear subspace.

The regular Lake build checks the book aggregate. The coverage inventory
tracks open source readings separately from compilation.
