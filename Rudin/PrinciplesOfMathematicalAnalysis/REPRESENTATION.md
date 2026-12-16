# Representation and foundations

## Scope and reuse

Use the pinned Mathlib v4.32.1 and Lean v4.32.1. This formalization gives
source-level declarations and direct descriptive aliases, with original labels,
reviewed statements, source spans and dependencies in the coverage registers.
Definitions are counted separately from propositions; the verified item count
is not a theorem count. Source axioms describing a field are properties of
Mathlib structures, not new Lean axioms. No proof placeholders are admitted.

The implementation follows source order through the Chapter 1 appendix, Step 6,
retaining two disputed passages as inventoried rather than verified.
The entire body has a paragraph-candidate register, but its full mathematical
inventory is unfinished. Only image-reviewed items are eligible for proofs or
verification. Unreviewed paragraphs are never promoted by successful compilation.

## Chapter 1

- **1.1–1.2:** Use `ℚ`, the actual sets of positive rationals with square below
  or above two, and Rudin's rational transformation `(2*p+2)/(p+2)`. Prove both
  displayed identities, strict improvement, and absence of extrema. The
  irrationality conclusion reuses Mathlib's rational-square criterion and
  primality of two; it does not formalize the book's parity proof as separate
  source results. No real square root is used to replace the rational witnesses.
- **1.3–1.4:** Use `Set α` and `ℚ`. The source's inclusion notation is non-strict
  (`⊆`); proper inclusion is `⊂`. Membership, emptiness, inclusion and equality
  are mapped to existing definitions with characterization lemmas. Carrier
  types retain the source's generality without constructing a universal set.
- **1.5–1.7:** `IsStrictTotalOrder` consists of irreflexivity, transitivity and
  trichotomy. Irreflexivity and transitivity give asymmetry, so its trichotomy
  is exclusive as required by 1.5. `OrderedSetStructure` packages this relation
  on a carrier. Subsequent lemmas use the equivalent `LinearOrder` interface;
  bounds are the existing `upperBounds`, `lowerBounds`, `BddAbove`, `BddBelow`.
  Results valid for arbitrary preorders/partial orders are generalized where
  this does not lose the source case. No carrier is assumed nonempty unless
  the source statement needs that hypothesis.
- **1.8–1.11:** Use `IsLUB` and `IsGLB`, with proofs of the source's strict
  characterization and uniqueness. The least-upper-bound property is an
  explicit proposition over nonempty bounded-above sets. Theorem 1.11 uses
  only this hypothesis on a linear order, not an assumed complete lattice or
  real-number instance. Empty and unbounded subsets do not acquire artificial
  suprema. Example 1.9(c) is the rational set of reciprocals of positive
  integers; index `n+1` avoids zero and lists exactly the source's sequence.
- **1.12–1.18:** `Field F` supplies the carrier operations and laws. Typed
  binary functions express closure (A1 and M1); the remaining clauses are
  explicit checked consequences of the structure. Mathlib uses total inverse
  with inverse zero equal to zero; source statements involving reciprocal
  cancellation retain the nonzero hypothesis. Notation 1.13(a) is checked for
  all displayed finite expressions; its ellipses denote the standard repeated
  operations, not additional analytic claims. Proposition 1.14 needs only
  `AddCommGroup`; 1.15 uses `CommGroupWithZero`. Ordered fields use `Field`,
  `LinearOrder`, and `IsStrictOrderedRing`, and both of 1.17's compatibility
  clauses are exposed explicitly. The source's distinction between arbitrary
  and ordered fields is retained.

- **1.19:** The theorem is an explicit existential over a carrier, field
  structure and linear order, with ordered-field compatibility, the
  least-upper-bound property and an injective strictly monotone rational ring
  homomorphism. Mathlib's `ℝ` is the witness. The homomorphism represents
  containing the rationals as a subfield up to their canonical embedding;
  preservation of addition, multiplication and positivity is also exposed.
  This does not count the appendix's Dedekind-cut construction as implemented.
- **1.20–1.21:** Positive integer exponents and indices use positive naturals.
  The archimedean result follows the source's supremum contradiction; rational
  density reuses Mathlib. Positive roots are represented using `Real.rpow` with
  reciprocal natural exponent, with existence, uniqueness and multiplicativity
  proved under the source's positivity hypotheses. This reuses previously
  proved Mathlib analysis, rather than claiming to reproduce the entire
  elementary root construction. The source sublevel set, its explicit member,
  upper bound and root-as-supremum property are proved as separate statements.
  The mixed-power sum uses the opposite enumeration order from the printed
  list, which is immaterial for a finite commutative sum.
- **Power-estimate exception:** The strict bound in the proof of 1.21 is false
  at exponent one. The original item remains `inventoried`; a non-strict bound
  for every positive exponent, a strict bound for exponents above one, and a
  concrete counterexample are registered as supporting lemmas. They are not
  substituted into the original item's verified count. See
  `coverage/issues.json`, `POWER-DIFFERENCE-EXPONENT-ONE`.
- **1.22:** Scaled floors represent greedy decimal truncations; a checked
  finite-sum identity and maximal-digit theorem relate them to the source's
  recurrence. Integer parts and digits use `ℤ`; fractional digits are proved
  to lie between zero and nine. Truncation lemmas hold for all real inputs,
  hence include the source's positive case. Arbitrary nonnegative decimals
  use a natural integer part and a sequence in `Fin 10`. Boundedness and
  existence of their supremum are separate from any claim that the digit
  sequence is greedy. The repeating-nine example proves why that distinction
  matters. The source converse remains `inventoried` pending an explicit
  canonical/general representation convention; no eventual-nine restriction
  is silently imposed.
- **1.23:** Reuse `EReal`, which is `WithBot (WithTop ℝ)`. Preserve the real
  embedding and its order, the two infinities, completeness, unbounded-set
  suprema/infima, and each specified finite-real arithmetic convention.
  Mathlib totalizes some operations not specified by Rudin; no additional
  source arithmetic claim is inferred for indeterminate expressions. Failure
  to form a field is expressed by failure of cancellation for this addition,
  not by the false assertion that the underlying carrier could support no
  alternative field structure.

- **1.24–1.29:** Reuse `Complex`, whose two real coordinates are precisely
  Rudin's ordered pair. Coordinate equality, addition, multiplication, negation,
  zero, one, and inverse are checked explicitly. The `Field ℂ` witness uses
  those operations; generic field laws already registered under 1.12 apply.
  Reusing this instance does not claim a line-by-line reproduction of Rudin's
  field-axiom proof. An injective real ring homomorphism expresses the real
  subfield, and `Complex.I` has the required pair coordinates.
- **1.30–1.33:** Use `starRingEnd ℂ` for conjugation and real coordinate
  projections for Re and Im. The source absolute value is defined as the real
  square root of the real part of the product with the conjugate. A separately
  counted supporting lemma identifies it with Mathlib's complex norm. The
  source claims include existence and uniqueness of the nonnegative root,
  the real-number cases, and every part of 1.31 and 1.33. Positivity of a
  real-valued complex product is expressed on its real coordinate, together
  with a proof that its imaginary coordinate is zero; no order on ℂ is imposed.
  Internal proof computations for 1.33 are linked to the enclosing results;
  the source's square-root proof is not claimed as a separate formal derivation.

- **1.34–1.35:** Finite complex sequences use `Fin n → ℂ`; index `j`
  corresponds to printed index `j+1`. The sum uses `Finset.univ`. The result
  also holds for the empty sequence, without weakening any source hypothesis.
  The Schwarz inequality retains conjugation on the second sequence. Its
  proof follows Rudin: a zero sum of squared norms forces every term to zero;
  otherwise the sum is positive. A pointwise coordinate-expansion helper
  derives the printed residual identity, whose nonnegativity gives the result.
  Local A, B, C abbreviations are explicit `let` bindings in that identity.
  The existing norm/absolute-value bridge applies to all these formulas.

- **1.36–1.38:** Use `EuclideanSpace ℝ (Fin k)`, Mathlib's `PiLp 2`
  model of real tuples. The ordinary function space carries a sup norm and
  would not represent Rudin's norm. Coordinate addition, scalar multiplication,
  and the origin are checked directly, and the module instance and vector laws
  record the real vector-space structure. `Fin k` index j corresponds to source
  index j+1. The definitions and theorems also extend to k=0; source cases k>0
  are included without changing their meaning.
  Define the source scalar product as a sum of coordinate products and the
  source norm as the square root of the sum of coordinate squares. Two helpers
  identify these with Mathlib's inner product and Euclidean norm. The proof of
  1.37(d) applies the formalized complex Schwarz inequality to real coordinates;
  (e) uses the squared-norm expansion and (f) uses subtraction, as in the source.
  The metric instance uses norm distance, checked explicitly. The real-line
  and complex-plane identifications are actual equivalences with the stated
  coordinate maps, with separate norm-preservation proofs.

- **Appendix Steps 1–3:** Define `appendix_cut_predicate` on `Set ℚ` using
  exactly the source's nonemptiness, properness, strict downward closure, and
  absence of a greatest member. The carrier `appendix_cut` is the subtype of
  rational sets satisfying this predicate. The pinned Mathlib
  `Mathlib/Order/Completion.lean` defines `DedekindCut` as the Dedekind–MacNeille
  completion, a complete-lattice construction whose principal lower sets can
  contain their greatest member. It is not Rudin's carrier and is not reused
  as though it were. Existing rational order, sets, and subtype order suffice.
  Strict order is proper inclusion; a helper checks agreement with inherited
  subtype order. Prove trichotomy from the lower-set property, and package
  strict total order in the previously defined source sense. No real-number
  completeness or identification with `ℝ` is used.
  For Step 3, define the union explicitly by existential membership. Nonempty
  and bounded-above hypotheses prove it is a cut; construct the resulting
  subtype element and prove it is the least upper bound. This establishes
  completeness of the ordered cut carrier without an assumed cut field.
  A supporting rational-lower-ray lemma supplies concrete examples of cuts.

- **Appendix Step 4:** Addition is the set of exact rational sums r+s with
  r and s in the two cuts. Prove this set satisfies all cut conditions before
  packaging it as a cut. The zero cut is the strict rational lower ray at zero.
  Commutativity, associativity, and the zero identity are proved by set
  extensionality and rational arithmetic. The negative cut uses precisely the
  source condition: there exists positive rational r with -p-r outside the
  original cut. Prove its equivalent membership formulation and all three
  cut conditions, then prove both inclusions giving the additive inverse law.
  The nontrivial inclusion follows Rudin's Archimedean argument. For any
  positive rational w, Archimedean integer bounds and
  `Int.exists_greatest_of_bdd` give an integer n with nw inside and (n+1)w
  outside the cut. With w=-v/2 this constructs the required representation of
  each negative rational v as a sum. The consecutive-multiples assertion is
  a separately registered source claim, not an assumed lemma.
  The source's five additive axioms are proved for the explicitly named cut
  operations. No global additive-group instance is introduced at this stage.

- **Appendix Step 5:** Retain the explicitly named cut operations. Derive
  cancellation by adding the negative cut to both sides, then prove each
  remaining consequence of Proposition 1.14: uniqueness of zero and inverse,
  and involutive negation. Two helpers supply the left-zero and left-inverse
  identities from commutativity. Prove inclusion preservation directly from
  membership in the sum set, obtain strict order preservation by cancellation,
  and deduce the source sign equivalence by translating inequalities. No
  pre-existing ordered-group instance or real-number interpretation is used.

- **Appendix Step 6:** Use a subtype of cuts strictly above zero. The product
  set uses the printed non-strict bound p≤rs with strictly positive rational
  witnesses in the two cuts (OCR incorrectly reads a strict sign). Prove the
  cut conditions and positivity before packaging multiplication on this subtype.
  The unit is the rational lower ray at one. Establish M1–M5 and distributivity
  separately; the source omits their proofs. Multiplication is not extended
  to zero or negative cuts here.
  Supporting lemmas characterize positivity and supply larger positive members.
  For the inverse, use the set of p strictly below 1/t for some positive t
  outside the original cut. This explicit formula is our proof infrastructure,
  not text attributed to Rudin. Prove it is a positive cut and its product is
  the unit; the difficult inclusion uses Step 4's Archimedean boundary lemma.
  Positive addition is the restriction of the existing cut sum. Distributivity
  is proved by rational witness manipulations, enlarging witnesses within cuts
  when necessary. No real-number interpretation or completeness is used.

The subsequent cut modules complete Steps 7–9, including signed multiplication,
the ordered-field structure and its real-field identification. The real-field
witness for 1.19 does not substitute for that explicit cut construction.
Chapter 2 topology is also formalized; integration remains outside this checkpoint.

## Compiler checks and foundational assumptions

The Rudin checker reuses the existing declaration registration, direct-alias
check, compiler `#check`, definitional alias equality (`rfl`), and transitive
`#print axioms` audit. Only `propext`, `Classical.choice`, and `Quot.sound` are
allowed. Mathlib's quotient-based rationals, set extensionality and classical
order reasoning can introduce these dependencies even for definitions or
elementary statements. The per-constant report is
`.lake/rudin-coverage/verification.json`; do not interpret source simplicity as
an axiom-free dependency report. No additional foundational axioms are added.

Source-image review checks fidelity; Lean compilation checks the stated formal
claims. Neither check substitutes for the other, and no complete-book claim
is made while source review or mathematical proofs remain unfinished.

## Cut-field completion and first exercises

The cut field is constructed from the source's rational sets and operations.
Signed multiplication uses zero cases and the sign of the product of positive
absolute-value cuts; three theorems check the printed sign formulas. Additive
and field structures are bundled only after their laws have been proved. No
transport of real-number multiplication or real completeness is used for this
construction. Inverses choose witnesses from the proved inverse-existence
result. Classical choices and quotients are audited by the compiler.

Rational lower rays preserve addition directly. An additive-homomorphism
argument identifies them with rational casts in the newly constructed field;
this proves multiplication preservation without circularly assuming it.
Complete-field uniqueness uses Mathlib's ordered-field isomorphism theorem.
Its conditional-complete-linear-order parameter bundles chosen suprema and
infima, the standard complete-ordered-field representation.

Exercises 6–7 use Mathlib real powers and logarithms to verify the source's
supremum-defined powers and every stated construction estimate. These are
complete proofs of the source statements, not an independent construction
of Mathlib's exponential or logarithm from those exercises. The B(x) exponent
bound is non-strict, as confirmed visually. Lexicographic complex order is a
separate relation and never becomes an ordered-field instance. Exercise 15
uses the complex Euclidean inner product, with an explicit bridge to the
source finite sums and a criterion covering zero vectors.

## Remaining Chapter 1 exercises

Exercise 16 uses the source Euclidean norm and an exact midpoint/perpendicular
subspace characterization. Dimension and connected-sphere library theorems
provide the infinite case; this is a different complete proof, not a claim
that the source uses topology before Chapter 2. The plane has exactly two
points in the overlap case; the line has no such points. The midpoint and
empty cases are dimension independent. Exercise 17's vector identity also
states its parallelogram interpretation (diagonals x+y and x-y; opposite
sides have lengths norm x and norm y).

Exercise 19's original positive-radius statement is false for equal centers.
It is never replaced silently: the all-center statement with radius at least
zero and the distinct-center statement with positive radius are supporting
results; a real-line counterexample is checked separately.

Exercise 20 has a distinct carrier retaining only cut conditions I and II.
It is not identified with the real field. Its inclusion order and bounded-union
suprema survive; exact sum addition has the closed zero ray as identity.
The open zero ray has no inverse, proving failure of A5 directly.

## Chapter 2: cardinality, metric topology and compactness

Source countability means countably infinite: a bijection with positive natural
numbers. At-most-countability is finite or countably infinite. Both have proved
bridges to Mathlib's `Countable`, which includes finite types. Initial segments
use positive integers up to n; n=0 supplies the empty finite set. The integer
enumeration is the source parity formula. Products in 2.13 have positive length.

Metric spaces use Mathlib distance structures, with a constructor from the source
axioms and explicit bridges for each topological definition. Source boundedness
requires an ambient center; the bornological bridge assumes a nonempty ambient
space. Cells extend the strict endpoint convention to arbitrary endpoints, with
required endpoint hypotheses stated in each theorem. Ambient spaces stay explicit.

Function-space examples use bounded continuous complex functions with the
supremum metric and L2 equivalence classes modulo almost-everywhere equality.
Supplemental image review of 7.14 and 11.34/11.37 confirms those references;
it does not constitute completion of those chapters. Raw measurable functions
would only give a pseudometric.

Every Example 2.21 table row records all four properties. Reciprocal points are
isolated, but zero is an external limit point. A real segment is open in the
line but not the plane. Compactness is a finite-open-subcover predicate with
a proved IsCompact equivalence; relative compactness uses the subtype metric.

## Compact intersections, perfect sets and connectedness

Nested closed intervals have explicit nonempty endpoint hypotheses; the proof
constructs their common point as the supremum of left endpoints. Cells include
degenerate and zero-dimensional cases as valid extensions. Compactness of cells
uses finite products and the Euclidean product homeomorphism; separate source
entries verify the diagonal bound and midpoint subdivision. The metric-space
limit-point equivalence uses Mathlib countable and sequential compactness, not
a claim to reproduce Rudin's particular proof in every step.

The perfect-set theorem uses Mathlib's continuous binary-sequence injection.
The Cantor set uses Mathlib preCantorSet, with the source's positive-stage
intersection proved equal to the library's zero-stage-inclusive intersection.
Stage zero, one and two, nesting, compactness, 2^n interval labels of length
3^(-n), endpoints retained in the set, and all integer-indexed middle-third gap
avoidance are explicit. Perfectness uses the binary-sequence homeomorphism and
an explicit no-isolated-points argument. Measure zero uses the self-similar
copies' volume scaling; it does not assume a later source theorem. These are
complete alternative proofs of the source conclusions.

Rudin's connectedness includes the empty set. The separated-partition definition
is proved equivalent to IsPreconnected, not IsConnected (which requires a
nonempty set in Mathlib). This convention is retained in every exercise.

Exercises 1-9 use integer polynomials for algebraicity. Polynomial coefficients
encode the source finite integer list, with nonzero polynomial equivalent to
not-all-zero coefficients. Complex numbers represent the Euclidean plane via
the norm-preserving equivalence already established in Chapter 1. Finite unions
and sequences use zero-based indices with the previously established positive-
index reindexing convention. Counterexamples are explicit sets, not merely
failures to prove the requested statement.

## Chapter 2 Exercises 10-21

The discrete and transformed metrics are checked against all source metric axioms. Exercise 12 uses the open-cover definition directly. The decimal set is the image of binary sequences under `Real.ofDigits` with digits 4 and 7; first-differing-digit estimates prove injectivity. Exercise 18 translates the Cantor set: the countable union of forbidden rational translates has measure zero. Exercise 20 uses the plane set containing both open half-planes and the origin, whose interior omits the imaginary axis. Source connectedness is preconnectedness, so the empty set remains allowed.

## Chapter 2 Exercises 22-30

Exercise 22 retains the literal countably infinite dense-subset definition.
For positive Euclidean dimension, the explicit rational-coordinate image is
countably infinite and dense. Exercise 23 defines a base by open-neighborhood
refinement, proves the union characterization, and provides a genuinely
countably infinite base: a finite metric base would force the ambient space
finite. Mathlib separability is used only through a proved implication from
the source definition.

The original Exercises 24 and 25 remain inventoried because finite spaces
contradict their strict countability convention. Separate supporting lemmas
prove the standard at-most-countable statements and the finite Unit
counterexample. The limit-point compactness equivalence already established
for 2.41 supplies Exercise 26; this is an alternative complete proof, not a
claim to follow the suggested proof point by point.

Condensation is defined by uncountability of every ball intersection and
proved equivalent to the neighborhood formulation. A countable base gives an
open union of basic sets with countable intersection with E. Its complement
is exactly the condensation kernel. Removing that countable remainder leaves
every neighborhood intersection uncountable, proving perfectness. Exercise 28
uses Mathlib's proved Cantor-Bendixson decomposition and separately establishes
the isolated-point corollary for countably infinite closed Euclidean sets.

For the corrected Exercise 29, intervals are nonempty open order-connected
subsets of the real line, allowing unbounded components. Connected components
supply the family, pairwise disjointness, coverage and countability. A separate
proof shows that the whole real line cannot be a disjoint union of bounded
open segments. The source's finite-endpoint statement is not silently changed.
Exercise 30 uses the complete-metrizable Baire theorem, proving both the
closed-cover conclusion and density/nonemptiness of dense-open intersections.
All these proofs retain the same compiler-audited foundational assumptions.

## Chapter 3: sequences, diameters and series

Sequences use natural-number indices; source positive indices are shifted by
one where formulas depend on the index. Finite initial shifts do not alter
limits. Definitions 3.1 and 3.8 retain the epsilon-index and epsilon-pair
predicates, with proved equivalences to Tendsto and CauchySeq. Subsequences
use StrictMono maps on natural numbers, and subsequential limits are explicitly
identified with filter cluster points. Concrete source examples retain all
three requested properties: convergence/divergence, boundedness, and range
finiteness/infiniteness. Powers of i start at exponent zero, a finite-index
shift of the source, with the same range and divergence.

Diameter uses the supremum of pairwise distances in the extended nonnegative
reals, preserving infinity for unbounded sets. Mathlib's real-valued diameter
returns zero on unbounded sets and therefore is not used as the source
definition without a boundedness hypothesis. Empty-set diameter is an explicit
extension; source assertions invoking Definition 3.9 carry nonempty-set
hypotheses. Completeness is proved equivalent to Mathlib CompleteSpace, and
rational incompleteness is proved from the dense rational embedding and the
irrationality of sqrt(2).

Series are limits of ordered partial sums over Finset.range, with proved
bridges to SummationFilter.conditional and the Cauchy criterion. Nonnegative
and eventually nonnegative real series are proved equivalent to unconditional
summability; general conditional series are never silently replaced by it.
Geometric, p-series, logarithmic and iterated-log tests retain their actual
index origins (zero, one, two or three) through explicit shifts.

Euler's number is defined by the reciprocal-factorial sum and identified with
Real.exp 1 by a proved HasSum statement. Its finite binomial-product expansion,
truncation estimates and limits, strict remainder bound, decimal error bound,
and irrationality are proved. The printed strict geometric majorant has explicit
small-index counterexamples and separately registered corrected bounds.

The unnumbered transcendence assertion is formalized over the rational field.
The proof uses the pinned LindemannWeierstrass.exp_polynomial_approx theorem,
an auxiliary integer polynomial with roots 1 through d, factorial error decay,
and a new prime-divisibility argument excluding integer exponential relations.
Clearing rational polynomial denominators and removing zero constant terms
connect this to Transcendental ℚ. This is a compiled proof, not an axiom or citation.

Root tests use the extended-real upper limit of positive-index roots of term
norms. Ratio tests require eventual nonzero denominators explicitly; Lean's
value for division by zero is never treated as the printed ratio. The convergence
parts prove absolute summability as well as ordered convergence; the divergence
parts contradict the necessary vanishing of terms. Boundary examples retain
both convergence possibilities. Corrected geometric bounds distinguish n=N
from n>N and preserve the unverified printed original separately.


Power-series radius uses the source reciprocal convention explicitly: alpha=0
has radius positive infinity. Mathlib EReal inverse at zero is zero, so it is
not used unconditionally. Positive-index root coefficients are shifted with
proved convergence bridges. All five examples include boundary behavior.

Dirichlet uses ordered partial sums and the printed finite-block estimate.
Absolute convergence is ordered convergence of norms, proved equivalent to
Mathlib summability of those nonnegative real terms. Conditional convergence
retains ordered convergence and failure of absolute convergence. The Cauchy
square counterexample is real-valued, hence also a complex-series example via
the existing real/complex embedding bridge. Its quantitative term lower bound
is proved, not merely non-summability.

Mertens preserves exactly one absolutely convergent factor. Its proof establishes
the triangular partial-sum identity and applies Mathlib Tannery to the finite
convolutions, with a summable majorant from bounded partial sums of the other
factor. Abel's product theorem uses the pinned complex Abel limit theorem and
absolute products inside the unit disk, then uniqueness of the boundary limit.
Remark 3.46's forward references are now discharged by the product and
rearrangement theorems and their conditional counterexamples.


Rearrangements are compositions with actual natural-number permutations.
Example 3.53 supplies both the index map and its inverse, proves the finite
three/four/two block identity, and establishes convergence of all partial sums
from convergence of every third partial sum plus vanishing terms. Its sum is
three halves the original sum, strictly above 5/6 while the original is below.

For Riemann's theorem, nonnegative and negative terms are enumerated by Nat.nth
in their original order. Infinite sign sets, strict monotonicity, exhaustiveness,
and divergence of both enumerated magnitude sums are proved. Zero terms remain
in the nonnegative enumeration. The first-threshold-crossing lemma uses a least
natural index and proves its overshoot bound. The full construction now uses
finite alternating blocks, with both prefix counts strictly increasing. The
sign schedule determines an injective index map; infinite use of both signs
proves surjectivity and hence an actual permutation of the source terms.

Thresholds are real sequences tending to arbitrary EReal endpoints. Block-end
estimates use max/min bounds and a final-term error tending to zero, avoiding
undefined arithmetic on opposite infinities. Exact count identities identify
block endpoints with rearranged partial sums. Bounds for every intermediate
partial sum show that all subsequential limits lie between the prescribed
endpoints; strict endpoint subsequences attain both. Thus the theorem proves
Rudin's actual extended-real lower/upper limits, including all infinite cases.


Exercises with positive source indices use zero-based sequences with explicit
n+1 denominators and recurrence checks. Exercise 6(d) includes a separate
well-definedness predicate and an exact negative-unity-root characterization
of undefined denominators; its convergence classification applies only where
the printed expressions are defined. The radius calculations retain EReal
zero/infinity conventions and coerce real fractions explicitly.

Exercise 11 uses exclusive prefix sums, so its source denominator s_n is
represented by prefix(n+1). The linear-index normalization has both a constant
divergent example and a strictly positive sparse example supported principally
on powers of two; the latter normalization converges. Exercise 12 uses actual
tsums of inclusive tails. Positivity, recurrence, monotonicity and convergence
to zero precede every division and the strict telescoping inequalities.


Cesàro means average the first n+1 source terms. The weighted difference is
zero at index zero and n(s_n-s_(n-1)) thereafter. The Tauberian theorem needs
only a finite nonnegative bound; its auxiliary strict estimate requires a
positive bound, explicitly separated from the false printed zero-bound case.
Euclidean extensions use the existing EuclideanSpace type and a proved linear
isometry into the first coordinate for all boundary counterexamples (k>0).
Newton iteration is recursive, with index zero representing source x_1.
Every division is justified by positivity; the limit, exact error recurrence,
and numerical estimates are proved independently of floating-point evaluation.


The fractional root iteration retains both parity subsequences; its absolute
successive-error ratio tends to a strictly positive constant below one, while
Newton's ratio tends to zero. Integer-root iteration is treated for every p>0
and every positive initial value, including the p=1 immediate solution.
The Cantor-series characterization uses real 0/2 digits and proves their finite
ternary encoding, summability and equality with the Chapter 2 Cantor set.

The completion in Exercise 24 is an actual Quotient of the subtype of Cauchy
sequences, with the source's vanishing-distance relation. A proved bijection
with UniformSpace.Completion induces the metric; its distance is proved to be
the limit of paired representative distances, independently of representatives.
The isometry then transfers completeness. Constant sequences give the source
embedding, proved isometric, dense, and surjective for complete spaces.
Exercise 25 extends the rational cast and proves a surjective isometry to ℝ;
its composition with the quotient isometry preserves every rational value.

## Chapter 4 • Continuity

A function on E is represented either on the subtype E or by an ambient
function with every assertion restricted to E. The latter allows the approach
point to be outside E. Definition 4.1 requires the Chapter 2 accumulation
predicate. Its epsilon-delta clause agrees with convergence on the punctured
relative neighborhood filter. Theorem 4.2 uses the Chapter 3 sequence predicate
and discards an initial segment to pass from eventual to universal membership.
Continuity includes the domain point, and isolated points are treated separately.
A quotient is used only where its denominator is nonzero. For limits, eventual
nonvanishing is proved. Compact extrema require a nonempty domain.

The circle is the unit complex circle, with both real coordinates proved to
be the stated trigonometric functions. Connectedness uses IsPreconnected,
which also permits the empty set. One-sided filters agree with the sequential
definitions on the appropriate half intervals. Order duality handles decreasing
functions. For prescribed jumps the index type is the set itself, avoiding
repeated weights and covering finite and empty sets. A summable majorant
justifies passing through the infinite sum. The strict and inclusive variants
have the same two side limits and differ at each selected point by its weight.

The extended line is EReal. Definition 4.33 as printed is recorded separately
from its version requiring nontrivial punctured approach. On a singleton the
literal predicate holds for every proposed value. This contradicts unrestricted
finite agreement and uniqueness. On proper approaches the definitions agree,
and the arithmetic lemmas exclude the indeterminate forms explicitly.

### Chapter 4 exercises

- Exercise 5 uses Tietze extension on a closed subtype. The vector result
  applies it component by component. The positive ray with the sine-reciprocal
  function rules out dropping closedness.
- Exercise 6 uses the graph in the product of the domain and codomain. In
  Exercise 7 the plane is the product of two real lines with the product
  metric. It gives the Euclidean topology. The explicit parabolic and cubic
  paths are continuous, and all affine lines are parametrized over the reals.
- Exercise 9 uses Metric.ediam, allowing infinite diameter. Exercise 10 uses
  convergent subsequences of close pairs. In Exercise 11 the alternative
  proof chooses a sequence from the dense domain at each point and uses
  completeness to define a limit. The distance estimate passes to limits,
  giving a uniformly continuous extension. Exercise 13 also uses Mathlib's
  dense extension theorem. Complete targets include real Euclidean spaces
  and compact metric spaces. The punctured real line shows the obstruction
  for general targets.
- Exercise 17 separates rational levels by one-sided isolation. This treats
  removable exceptions and both directions of a jump. Exercise 18 uses
  reduced Lean rationals. For each fixed denominator, the scaled integer
  lattice with the approach point deleted is closed.
- Exercises 20–22 use Metric.infDist with nonemptiness where required.
  The empty set has a separate zero-set witness. In Exercise 22 the separating
  function has values in the closed unit interval, so open half-lines give
  the same inverse images as Rudin's relative half-intervals.
- Exercises 23–24 use ConvexOn with a proved strict-weight criterion.
  For midpoint convexity, the maximum of the difference from a chord is
  bounded by half itself using a midpoint with one endpoint.
- Exercise 25 uses pointwise set addition and the dense subgroup generated
  by an irrational and one. Exercise 26 factors through the range subtype,
  and uses the half-open angle interval between two compact circles for
  failure without compactness.

## Chapter 5 — Differentiation

The limit of slopes uses the punctured relative neighborhood on the source
interval. Nondegeneracy supplies uniqueness, including at endpoints. Use
HasDerivWithinAt there and HasDerivAt at interior points. Derivatives are
with respect to a real parameter even for complex or vector targets.
Separate differentiability hypotheses prevent Lean's default derivative
at a singularity from serving as evidence of existence.

The quotient theorem uses EReal for the target limit and real functions
for numerator and denominator. The infinite-denominator case uses secant
estimates. Taylor's theorem uses interval derivatives and a continuous
lower derivative tower, with the extra derivative only in the interior.
The vector estimate uses real inner products. For Exercise 11, the odd
function x |x| has identically zero symmetric difference at zero, while
its first derivative has a corner there.

### Exercises 13–21

Exercise 13 uses the even real amplitude |x|^a on nonzero inputs. The
printed x^a lacks a real interpretation on all negative inputs for arbitrary
a. The original is tracked under OSCILLATORY-REAL-POWER. The proof uses
two positive sequences with different limiting phases to show necessity.
An absolute envelope gives sufficiency on both sides. The powers controlling
the function and its first two derivatives are a, a−1−c and a−2−2c.
Differentiability at zero is checked explicitly. Derivative bounds on
[-1,1] use the formulas away from zero, which already force parameters
large enough for the relevant derivative to exist at zero.

Exercise 15 uses normed real spaces and a quadratic upper bound for the
first-order error. Taking the discriminant avoids dividing by the second
derivative bound. The sharp scalar example uses actual least upper bounds.
Exercise 18 uses n+1 for the positive order in the text, so the divided
difference has derivative order n. It only needs differentiability of
the preceding orders. Exercise 19 chooses two reciprocal phases whose
secant limit is −2/π. Exercise 20 takes the vector Taylor bound with
denominator n! and a uniform bound on derivative n+1. Exercise 21 applies
the smooth support theorem to the open complement.

### Exercises 22–29

Iteration starts at index zero in Lean. The square-root parameter is s²
with s positive. The coordinate (x−s)/(x+s) squares under Newton iteration
and scales by (1−s)/(1+s) under the fractional iteration. This also
explains the change of direction when the parameter crosses one.

For Exercise 25, strict descent holds while the error is positive. The
identity function reaches its root in one step. The unqualified original
is tracked under NEWTON-STRICT-DESCENT. The one-step estimate permits
M = 0, while the iterated expression with 1/A assumes A > 0. Only points
from the root up to the initial iterate enter the convergence proof.
The real cube root is characterized by the inverse equation, avoiding
any convention for real powers of negative inputs.

The differential inequalities use relative interval derivatives. The
Gronwall estimate works in normed spaces. For the square-root equation
on [0,b], the last zero r determines all values, including r = b for
the zero solution. The coordinate version of the system theorem uses
the maximum norm on finite tuples. For order n+1, the state contains
the derivatives from zero through n. The last component uses the given
forcing term minus the finite sum of coefficient products. A common
forcing term cancels in the uniqueness proof.

## Chapter 6 — The Riemann–Stieltjes integral

The source defines integrability by equality of upper and lower Darboux
integrals. Mathlib's Stieltjes measure is useful for measure integration,
but changing to a measure integral alone would lose the closed-cell
oscillation test. In particular, the placement of a jump and the value
at the jump matter. This chapter uses Mathlib's conditional completeness
of the reals, compactness, continuity and order results directly.

A partition is encoded by a finite list of cuts with implicit endpoints.
CellSum starts with the supplied cell cost and splits at interior cuts.
The two recursive calls only consider cuts inside their own subinterval.
For the costs used here repeated vertices have zero cost. Extraneous
cuts are ignored. CutOrderAndMultiplicityIrrelevant proves equality for
lists specifying the same interior vertices. Appending lists realizes
union, and AdditivityAtExistingCut permits subdivision. The one-cell
partition is the empty list. On a singleton interval its weight is zero.

CellSup and CellInf use the image of the entire closed cell. UpperIntegral
and LowerIntegral use the infimum and supremum over all cut lists.
RSIntegrable includes ordered endpoints, a nondecreasing integrator and
bounded integrand. RSIntegral selects the lower value, used as a common
value only under integrability. The ordinary case uses the identity
integrator. Tags depend on the endpoints of a cell. Any choice on a given
partition extends to other cells by choosing their left endpoint.

For 6.9 the equal-increment construction is proved separately. The gap
proof uses uniform continuity of the integrator and telescoping variation
of a monotone integrand. For 6.10 finite induction isolates one exceptional
point at a time, allowing a one-sided neighborhood at either endpoint.
For 6.11 a single affine oscillation bound combines the two groups of
cells in the text. The common-jump counterexample uses a sign step as
both integrand and integrator.

### Properties, density and substitution

An approximation lemma identifies a proposed value when lower and upper
sums can bracket it arbitrarily closely. Linearity is proved by explicit
sum estimates with sign reversal for negative scalars. Splitting at a
cut includes the singleton case. UnitStep is zero at the jump. AtomicMass
sums weighted translates with nonnegative summable weights indexed from
zero. HasSum over finite subsets proves convergence and the value even
when jump locations repeat.

The density comparison preserves both Darboux extrema, independently
of integrability of the bounded integrand. The mean value theorem uses
continuity on the closed interval and derivatives only on the interior.
Changing variables uses direct transport and lifting of partition cuts.
The primitive has a relative derivative at each continuity point,
including endpoints. Integration by parts follows from the product rule.

### Vector integration and length

Real Euclidean coordinates use Mathlib's EuclideanSpace, as in Chapter 1.
Integration acts on each coordinate. The norm bound uses inner-product
projection onto the vector integral. Curves use parameterized mappings
with explicit interval domains. Polygonal sums apply CellSum to chord
lengths. Rectifiable requires a bounded set of polygonal lengths.
CurveLength uses the real conditional supremum, so statements assigning
finite lengths require boundedness. Infinite length means unbounded
polygonal lengths. For continuously differentiable curves the vector
mean-value estimate bounds chord error relative to any speed sample.
Fine common refinements give both inequalities for the supremum.

### Chapter 6 exercises through 12

The jump tests use one-sided continuity and include a freely chosen central
step value between zero and one. Improper integrals require integrability
on every truncation and convergence of its ordinary integral at the moving
endpoint. The product convergence proof applies the finite Hölder bound
to tails. The quadratic seminorm uses the same Stieltjes integral, so no
identification modulo null sets is needed. The approximant joins sampled
endpoint values linearly and bounds squared error by a Darboux gap.

### Chapter 6 exercises 13–19

For the moving integrals, the residual is the difference between the
scaled integral and the leading cosine terms. Two integrations by parts
give explicit bounds of 5/x and 3 exp(−x). The Fresnel limit sequences
round squared phases up to multiples of 2π and add a phase of 0 or π.
The improper sine integral converges by a uniform Cauchy tail bound.

The derivative in Exercise 15 is relative to the closed interval. Equality
in the quadratic estimate would force a zero solution by Exercise 5.26.
In Exercise 16 the zeta series starts at n + 1 for natural n starting at
zero. Both densities absorb the factor s. The powers use real exponents
on [1, ∞). The fractional remainder converges for every positive s, while
the series and its two integral identities require s > 1.

Exercise 17 compares simultaneous Darboux sums using a mean-value point
in each cell. Monotonicity splits each integrator increment there, with
the two parts weighted by opposite endpoint values of G. This allows
jumps of the integrator.

The third angle in Exercise 18 is 2π t sin(1/t), with the factor t
confirmed on PDF 150. Its continuous extension at zero has angle zero.
The imaginary parts of successive peak chords give a harmonic lower
bound on polygonal lengths. Reparametrization preserves the entire set
of polygonal lengths, including in the unbounded case. Equality of
conditional suprema then gives equality of finite lengths whenever
either curve is rectifiable.

## Chapter 7

Functions are total with an explicit domain set, or have that domain as
their type. Natural indices start at zero. Partial sums use Finset.range
and count terms. A series printed from one is reindexed or has a zero
initial term. Pointwise series convergence uses ordered partial sums,
including for conditionally convergent series.

Uniform convergence uses TendstoUniformlyOn. The non-strict epsilon
formulation is equivalent by halving epsilon. Extended nonnegative
distances give the supremum criterion a value even for unbounded errors
and the empty domain. The interchange theorem uses any nontrivial
filter containing the domain, including the punctured neighborhood at
an accumulation point. BoundedContinuousFunction supplies the supremum
metric, its topology and completeness.

Chapter 6 provides real and complex Stieltjes integrals throughout 7.16.
Relative derivatives include endpoints. The triangular wave is the norm
on the additive circle of period two. For 7.20 the separate Lebesgue
argument uses Mathlib interval integrals and dominated convergence.
Countable selection uses sequential compactness of a countable product
of compact balls. Metric equicontinuity in the book is uniform
equicontinuity in Mathlib.

The polynomial theorem uses Mathlib approximation for each component.
The separate convolution construction treats the reduced zero-extended
case, normalizes the kernel by the ordinary Chapter 6 integral and
represents each translated moment by a polynomial. Arbitrary bounded
function spaces can use a discrete domain for bounded continuous maps.
The algebra predicate allows an empty family. Nonempty families have
a nonunital subalgebra structure. On compact spaces the real proof uses
polynomials vanishing at zero and Mathlib's lattice density theorem.
The one-point and uniform approximation statements are consequences
of that density result. The complex reduction uses the real-valued
members of the algebra and continuous inclusion into complex maps.

### Chapter 7 exercises through 19

Schoenberg's construction uses infinite binary expansions including the
all-ones expansion of 1. Ternary shifts discard even integer multiples
by periodicity. The dilations in Exercise 15 only constrain [0,∞).
Exercise 17 reuses the metric statements of 7.7, 7.9, 7.12 and 7.22,
the complete-space versions of 7.8 and 7.11 and the normed-space
statements of 7.10, 7.17, 7.24 and 7.25. Finite-dimensional real
Euclidean spaces are complete and proper. The additional proof for 7.16
passes to coordinates in Chapter 6's Stieltjes integral.
Exercise 19 uses the complex bounded continuous function space and its
supremum metric.

### Chapter 7 exercises 20–26

Exercises 20 and 22 use the real Riemann and Riemann–Stieltjes
integrals from Chapter 6. In 21, restrictions of complex polynomials
to the unit circle give exactly the finite sums of nonnegative Fourier
modes. The first moment is a continuous functional by parametric
integration. The complex mean-value theorem makes it zero on that
algebra, while the reciprocal has nonzero moment. Exercise 23 uses
actual polynomial recursion. Exercise 24 uses the full domain for
distance differences, so it needs no separability hypothesis.

In Exercises 25 and 26, J denotes [0,1]. The polygon with index n
uses n+1 equal cells. Its auxiliary slope is constant on each cell
open at the left and closed at the right. The interior derivative is
proved separately. At a corner the two slopes can differ. The scalar
residual is defined to be zero at all nodes, as in the book. Its
Riemann integrability follows from the finite-exception criterion of
Chapter 6. The polygon and limiting integral equations use Mathlib
interval integrals, where finite changes preserve the integral.

The compactness argument works in a proper real normed space. The
scalar and Euclidean conclusions specialize the same proof. Uniform
continuity on the compact strip cut out by the solution bound controls
the residual. Extending the limiting right side constantly outside
the time interval gives a primitive with ordinary endpoint derivatives.
No Lipschitz condition on the field or uniqueness is assumed.

## Chapter 8

The real variable acts by scalar multiplication on coefficients in a
complete real normed space. This includes real and complex coefficients.
A positive convergent test point gives interior estimates. On an open
interval choose such a point between the evaluation radius and the
endpoint. This also handles infinite radius by arbitrary finite tests.
The derivative series starts at index zero after shifting by the order
of differentiation. Falling factorials are Nat.descFactorial.
Mathlib's multilinear series changes the center and the center derivative
formula recovers its coefficients. Abel limits use initial segment sums
to include conditional convergence. Complex.exp is identified with the
factorial series. The strict rational cut in (33) is proved separately
from Chapter 1's non-strict cut.

The logarithm and real powers have positive arguments. The oriented
interval integral covers both sides of one. Chapter 6's curve length
gives arc length for the exponential parametrization. Theorem 8.8 uses
Mathlib's algebraic closedness of the complex field. The minimum and
phase claims are separate results, without reproducing the entire
contradiction argument. Fourier frequencies are integers with symmetric
finite cutoffs. The normalized coefficient uses the complex interval
integral. The calculations in 8.9 apply to finite sums of continuous modes.

The interval model for 8.10–8.13 is complex L² with ordinary restricted
volume. The inner product is linear in the second argument. Functions
equal almost everywhere give the same coefficients. The real modes
are represented by paired complex modes, with their pointwise formulas
checked almost everywhere. Finite sums use arbitrary finite index sets
for 8.11 and symmetric integer intervals in 8.13. The sine quotient is
asserted only where its denominator is nonzero. The finite sum defines
the kernel everywhere. The convolution formulas need interval integrability
and periodicity, without any pointwise convergence assumption.

For 8.14 the pointwise representative is bounded, periodic and measurable
almost everywhere for Lebesgue measure. The local estimate refers to actual
values. The quotient uses a complex exponential denominator and two
integer frequencies. Its value at the singular point does not affect
integration. For 8.15 continuous periodic functions descend to AddCircle.
For 8.16 the squared norm on the period is divided by 2π. Finite subsets
of the integers give unconditional convergence, then symmetric frequency
bands recover the printed partial sums. The L² formulation applies to
bounded Riemann integrable functions on the interval.

The positive real gamma function in 8.17–8.21 uses Mathlib's Gamma.
The real beta integral agrees with Mathlib's complex integral by casting
on the integration interval. Weighted AM–GM on normalized densities gives
log convexity. The sine-squared change of variable compares integrals on
open intervals so that singular endpoint values have no effect.

For 8.22 the correction h is the integral from zero to one of
2t/(1+ut), giving value one at zero without a division by zero.
The rescaled integrand uses the equivalent cutoff -1 < √(2/x)s.
The issue STIRLING-ZERO-CUTOFF tracks part (c) on printed page 195.
At x = 2 and s = -1 the integrand is zero by definition. The proof
uses the nonnegative lower bound and the strict Gaussian upper bound.
The real limit uses dominated convergence. The factorial form follows
by restricting the argument to the natural numbers.

Exercise 1 composes the smooth one-sided exponential with the squaring
map. Exercise 2 numbers rows and columns from zero and proves each inner
sum before the two outer sums. Exercise 3 uses extended nonnegative reals
to retain divergence to infinity. Exercise 6 classifies the identically
zero solution separately. Exercise 9 proves the printed digits using the
exact 128th harmonic number and explicit logarithmic error bounds.
Exercise 10 uses the sum over smooth numbers to recover the finite product
bound for all primes at most N.

Exercise 11 uses measurability on the positive half-line and boundedness
on each initial finite interval, both consequences of local Riemann
integrability. Exercise 12 uses the periodic indicator of cos x ≥ cos δ.
The sine series is an ordered limit of partial sums. The squared series
is summable without ordering. Right-endpoint step functions converge
under the integrable majorant 2/(1+x²), giving the integral as δ tends
to zero. Exercise 13 applies interval Parseval on [0,2π] to the identity,
whose endpoint choice has no effect. Exercise 14 specializes Mathlib’s
Bernoulli cosine series at |x|/(2π) and uses its fourth-power zeta sum.

Exercise 15 defines the Fejér kernel by finite averaging, including
at multiples of 2π. The quotient formula applies off its removable
singularities. For Exercise 16 the unilateral limits are the limits of
f(x−t) and f(x+t) as positive t tends to zero. Symmetry reduces the
proof to the same concentration estimate used for uniform convergence.
A single possibly exceptional point has zero measure.

Exercise 17 uses the half-open period to permit endpoint jumps.
Translating by half a wavelength negates the mode. The part of the
interval crossing the period boundary has length π/|n|. Bounding its
contribution gives the required coefficient estimate. Chapter 3
Exercise 14(e) transfers convergence of the means to partial sums.
The local case periodizes a monotone extension and uses localization.
Exercise 19 takes complex values and assumes α/π irrational, as printed.
Exercise 20 represents the requested graphs by their piecewise functions
and computes both integrals by summing affine cells.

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

## Chapter 9

Real submodules encode the nonempty sets closed under addition and scalar
multiplication in 9.1. Families indexed by finite types express linear
combinations. The dimension criterion uses the existence and nonexistence
of independent families on consecutive finite ordinals. Algebraic maps
become continuous linear maps by finite dimensionality. Their operator
norm equals the unit ball supremum. Positive dimension in 9.6 and 9.8
allows arbitrary real bounds and reciprocals of inverse norms. Units of
the endomorphism ring carry both inverse identities.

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

The scan on PDF 290, line 45, requires a C² vector potential in 10.43(b′). Exactness directly supplies a C¹ potential, proved as a separate consequence. The [counterexample](RegularityArgument.md) refutes the stronger regularity on all of ℝ³. In `Regularity.lean`, `VectorPotentialGaugeCriterion` proves the precise remaining condition. For any C¹ potential G of F, a C² potential exists exactly when there is a C² scalar u such that G + ∇u is C². Indeed, the difference of two potentials has zero curl, so part (a′) supplies u. Conversely the added gradient has zero curl by part (a). This equivalence does not establish existence of a regularizing u. For 10.43(a′), the specified gradient determines all first derivatives, so the scalar potential gains the required derivative. Surface area uses Euclidean length, and tagged box convergence justifies weighted tangent-plane approximation. The torus change of variables uses interior injectivity with a null boundary.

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

`PlanarDivergenceNecessary` specializes the proposed C² potential conclusion to all of ℝ³. Given a C¹ scalar f on the plane, lift it to (0,0,f(x,y)). The divergence is zero. If G is a C² potential, restricting (G₂,−G₁) to z = 0 gives a C² pair of divergence f. The proof uses linear projection and inclusion and the chain rule. The nested strip argument disproves this necessary condition and `PrintedVectorPotentialConverseRefuted` specializes the printed domain hypotheses to the identity equivalence.

The corrected 3.2(c) uses the maximum of a nonempty finite set containing 1 and the initial distances, with sequences indexed from zero. The integer-indexed Cantor gap proof chooses the first integer above a·3^m/3 and checks both endpoints before applying the existing exclusion lemma.

## Corrected formulations

[CORRECTIONS.md](CORRECTIONS.md) follows the original page order. The convention for 1.22 permits every digit string as a representation of its supremum. Chapter 1 also characterizes agreement with every greedy truncation by the absence of an eventual tail of nines. In 5.13 the real amplitude is |x|ᵃ on both sides of zero. In 5.25 the error recurrence gives a formula with no division by the curvature constant. Zero curvature forces zero error after the first iteration.

For 9.31 the Hessian is the Fréchet derivative of the first derivative. Injectivity of this linear map into the dual is nonsingularity in finite dimensions. At a critical point the degree-two polynomial from 9.30 is the function value plus half the diagonal Hessian. A semidefinite nonsingular form is definite, since any zero of a nonnegative quadratic form minimizes it and has zero derivative. Compactness of the unit sphere gives a uniform margin. The normalized remainder then gives the local sign, and testing along each ray gives the converse. Negating the function treats maxima. The earlier quartics still disprove the weaker printed hypothesis.

For 11.10 the existing extended metric descends to the separation quotient. The finite-distance component of any base class inherits an ordinary metric by the triangle inequality. In 11.42 completeness of the measure suffices for measurability of arbitrary almost-everywhere modifications.
