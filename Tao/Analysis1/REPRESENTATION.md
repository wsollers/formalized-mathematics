# Analysis I: mathematical conventions

Use the repository's pinned Mathlib. `Tao.lean` and `Tao/Analysis1.lean`
collect imports without changing the Lake configuration. A record's `file`
is relative to this directory. The namespace for Chapter 1 is
`Tao.Analysis1.Chapter01`. Each readable alias refers directly to the
source-labelled declaration; helpers and aliases do not add records.

## Chapter 1

- A series in a specified order is a limit of initial sums over
  `Finset.range n`, not an unconditional sum. The matrix in Example 1.2.5
  has finite support in each row and column. Both **iterated** sums exist;
  no joint summability is assumed.
- Compact interval integrals compute truncations. The improper integrals
  use `Tendsto` with independent cutoffs at the two ends of the real line.
  In Example 1.2.6 the reversed outer integral is independent of the value
  assigned to the divergent slice at zero.
- A punctured limit ignores the assigned value at its center. `limUnder`
  in an iterated limit is justified by convergence of the relevant inner
  limits, at least eventually in the outer variable.
- Coordinate derivatives use one-variable restrictions. Total
  differentiability on the plane is stronger, as shown by the diagonal
  test for the first partials in Example 1.2.11.
- In Example 1.2.13 the ambient plane is `EuclideanSpace ℝ (Fin 2)`.
  The Hausdorff bound concerns whole polygonal traces, while length is
  the sum of individual Euclidean edge lengths.

## Chapter 2

- In `Tao.Analysis1.Chapter02`, `ℕ` includes zero and `ℕ+` starts at
  one. `Generated` witnesses membership by a chain from zero. A model's
  carrier, point and total self-map encode the first two Peano requirements.
  `PeanoLaws` adds the other three, with induction over all predicates.
  This full induction, not a first-order fragment, supports the proof
  that arbitrary such presentations are isomorphic.
- The four-cycle and the five-state counters have different successors.
  Unsigned two-byte arithmetic wraps modulo 65536. The half grid uses
  `ℕ × Bool`, with the second coordinate selecting the extra half.
- `AddByCounting` and `MultiplyByAdding` recurse on the **left** input;
  `PowerByMultiplying` recurses on the exponent and starts at one even
  for base zero. Right-input laws connect the operations to Lean's
  ordinary arithmetic. `Positive` means nonzero. `GapLe` and `GapLt` use
  an additive witness, with distinct endpoints for strict comparison.
- `DivideByCounting q n` counts up to the dividend `n` with a carry at
  `q`. The reconstruction and remainder bound require a positive divisor.
  The comparison with `n / q` and `n % q` follows the independent proof.
- `Illustrations` is not an input to the arithmetic development. It
  handles the opening decimal questions by positional lists (units
  first) and limits of ordered truncations. For the aside on infinity,
  a p-adic number can have an unending digit expansion, not infinite
  norm. Induction by adding one fails on the full p-adic field.

## Chapter 3

- `Tao.Analysis1.Chapter03` uses `Set α` for subsets of a fixed type,
  subtypes for their elements and `ZFSet.{0}` for pure nested sets.
  Tagged sums distinguish atoms from sets in mixed examples. An object
  that is not a container gives `none`, not a negative membership test.
  The four number systems in the size example carry four distinct labels.
- The set axioms are properties of these representations. In particular,
  replacement in the pure model ranges over the small subtype of inputs
  having an output. Axiom 3.8 is a **hypothetical** comprehension scheme
  on a common object type with a membership relation. Its consequences
  are conditional and the Russell argument refutes it. Regularity uses
  `ZFSet.regularity` or, in a graded model, the least occupied level.
- “Range” in a function signature means codomain, not `Set.range`. A
  total single-valued relation determines a map by unique choice. A
  partial function retains both the chosen source and target subsets.
  The finite maps in Example 3.3.21 decode target labels by adding 3,
  2 and 3 respectively. “Two-to-one” in Remark 3.3.16 records a collision,
  not a claim about the exact size of every fiber.
- The power set is obtained from binary maps by replacing each with its
  fiber over one. In the reverse direction Exercise 3.5.11 starts with
  the ordinary subset construction on the product, separates functional
  graphs, then replaces them by the corresponding maps. It does not
  invoke the forward derivation. A family intersection starts from a
  chosen member, and its independence of that choice is proved.
- Position `i : Fin n` represents position `i.val + 1`. `ShiftCountingLabels`
  gives the equivalence with the inclusive interval from one through `n`.
  Tuples are functions, or surjections to their bundled exact range in
  Exercise 3.5.2. Flat and nested triples have different shapes connected
  by equivalences. Finite choice appends a final entry by induction;
  arbitrary choice uses `Classical.choose`.
- Exercise 3.5.12 assembles compatible finite traces. The stronger
  version constructs a least closed graph using only the Peano laws,
  without natural order or prior recursion. The complementary cut
  conditions (a)–(f), uniqueness of the cut and uniqueness of the
  restricted trace are separate results. The alternative numerals
  exercise uses this order-free construction.
- `Equinumerous` is existence of a bijection, even for infinite types.
  `HasCardinality X n` counts against one-based labels. Its bridge to
  `Nat.card` requires `Finite X`: zero by itself would also be returned
  for infinite types. Deletion closes the missing label explicitly;
  the counting laws for products, functions and disjoint sums give
  arithmetic identities by transporting counts through bijections.

## Chapter 4

- `Tao.Analysis1.Chapter04.Difference` quotients natural pairs by cross
  addition. `Fraction` quotients integer pairs by cross multiplication;
  the denominator is nonzero but may have either sign. The operations
  descend to these classes. The ring and field identities are proved on
  representatives. The maps `differenceValue` and `fractionValue` are
  bijections respecting arithmetic, allowing subsequent use of `ℤ` and
  `ℚ`. Reciprocal and division on classes require a nonzero argument
  and divisor respectively. A numerator belongs to a representative,
  not to the whole class.
- Integer comparison uses a natural increment. Positive rationals have
  positive integer numerator and denominator witnesses. Separate bridges
  relate the sign and difference comparisons to ordinary order.
  `RationalDistance` takes values in `ℚ`, not `ℝ`. `Close ε x y` includes
  positivity of `ε` and the **weak** distance bound. For nonpositive
  budgets the text's hypothetical comparison concerns the bound alone.
- Natural powers start at one, including at base zero. Negative powers
  require nonzero bases. The integer laws reduce to the natural laws by
  representing exponents as differences or splitting their signs.
- The floor interval follows from Chapter 2 division applied to the
  magnitude of the numerator, with a remainder adjustment for negative
  fractions. Infinite descent uses index zero; the counterexamples start
  at minus one and one. The missing square is proved by iterating the
  smaller natural solution, not by invoking irrationality over the reals.
- The gap arguments use rational lower sets with no rational least
  upper bound. Decimal index `n` counts fractional digits, so the displayed
  list starts at `n = 1`. Natural integer square roots give the digits.
  Approximation, the Cauchy bounds and the obstruction to a rational
  limit are expressed with rational tolerances only.

## Chapter 5

- `FromIndex m` uses all integer labels at least `m`. `SequenceLabels m`
  identifies offset `i : ℕ` with `m + i`. For example, `harmonic i` is
  `1/(i+1)` and `decimal i` is the Chapter 4 truncation at `i+1` places.
  The nines stream that starts with zero and the one starting at 0.9
  differ by one shift. Rational tolerances are positive and inequalities
  weak. A tail cutoff depends on the tolerance, not on the indices tested.
- `RationalCauchy` is equivalent both to `IsCauSeq abs` and to the metric
  `CauchySeq` predicate. `Rep` is `CauSeq ℚ abs`. Mathlib constructs `ℝ`
  from this rational completion: `FormalLimit` is `Real.mk`, not a choice
  of an analytic limit. `SameClass` identifies equality with `Equivalent`
  on representatives. `FormalLimitConverges` then proves actual convergence
  of the embedded terms. The full uniform-space comparison is in `Bridges`.
- The reciprocal operation first replaces finitely many entries of a
  representative of a nonzero class to get a uniform absolute gap. The
  inverse estimate and two evaluations of a triple product give existence
  and independence. Signed gaps on **some** representative correspond
  to strict signs; for an arbitrary representative of a nonzero class the
  corresponding bound is eventual. Pointwise weak order passes to classes,
  but strict order can collapse to equality.
- At resolution `n ≥ 1`, choose the first integer `m` with `m/n` an upper
  bound, by natural well-ordering from a known lower grid point. The upper
  and preceding grid streams represent the same class. This gives the real
  `IsLUB` before comparison with `sSup`. `ExtendedSup` uses `EReal` for
  the empty and unbounded cases. Reflection gives the dual `IsGLB` result.
- `RootOf` uses the constructed least upper bound on a nonnegative cut
  with positive degree. A two-sided power estimate proves its defining
  equation. The root is strictly positive exactly for a positive radicand.
  `FractionPower` allows any integer numerator and any positive natural
  denominator on a **positive** base. Clearing denominators proves
  independence and the rational laws. Comparison with `Real.sqrt` and
  real exponentiation follows these proofs, not the reverse.
- The independent opening asides use the pinned Lindemann–Weierstrass
  **estimate**, not an assumed transcendence theorem. Gaussian-integer
  evaluations handle the cosine example. For π, conjugate subset sums
  preserve multiplicity, and Galois invariance and denominator clearing
  give the integral obstruction. These scripts are separate from the
  rational construction. **Lean was not run and the proofs remain unverified.**

## Chapter 6: Limits of sequences

- `RealFrom m` uses integer labels in `Set.Ici m`. `offsets` composes
  with Chapter 5's `SequenceLabels m`, so offset `i` means `m + i` even
  for negative `m`. The pair and limit tests transport their cutoffs
  both ways. Counts, unit fractions, geometric powers and root degrees
  start at one. `alternating` starts positive at zero; `signsOne` starts
  negative at one. The π truncations start with zero decimal places.
- A positive tolerance admits **equality** at the boundary. Halving
  the tolerance bridges weak estimates to `CauchySeq` and `Tendsto`.
  `Approaches` names convergence to a specified real; `Converges` is
  existence and `LimitOf` needs a proof of that existence. The argument
  identifying a formal rational limit repairs a finite prefix and uses
  both order bounds from Exercise 5.4.8. Inverse and quotient laws retain
  the nonzero terms and nonzero limiting denominator.
- `SeqSup` and `SeqInf` use the embedded range in `EReal`. `TailSup`
  and `TailInf` include the cutoff. `UpperLimit` and `LowerLimit`
  take the opposite extremum over those tails; `EnvelopeBridge` gives
  the corresponding filter formulas. Equal infinite endpoints do not
  imply real convergence. `Adherent` needs one hit, `Continually` one
  on every tail, and `LimitPoint` recurrence at every positive tolerance.
  Only Exercise 6.4.8's `ExtendedPoint` adds the unboundedness tests.
- Subsequences use strictly increasing maps from `ℕ` to `ℕ` with both
  sequences indexed from zero. `firstHits` starts at zero and minimizes
  the index at each later step with tolerance `1/j`. `escapes` uses
  the proposed magnitude thresholds including zero; the reciprocal
  selection uses `escapes (i+1)` to avoid an undefined first reciprocal.
  The two decimal components use the interleaving on PDF 166. The
  omitted-term counterexample specifies its continuation explicitly.
- `RealPower` requires a positive base and chooses the limit of
  Chapter 5 rational powers. For bases above one a root mesh controls
  the Cauchy estimate; reciprocal reflection handles bases below one.
  The exponent difference tends to zero, proving independence of the
  approximation. Constant streams recover rational powers. The bridge
  to `Real.rpow` identifies the constructed operation, and the addition
  law is also proved by limits of sums of rational approximants.

## Chapter 7

- `IntervalTotal m n` sums `(n+1-m).toNat` terms, starting at the
  integer `m`. Every assignment on the closed interval extends, and
  values outside it are immaterial. `EnumeratedSum` uses Chapter 3's
  one-based labels. Deleting a matched entry gives independence of the
  enumeration; the bridge to `Finset.sum` includes the empty case.
  Products use the empty value one, not logarithms. Pointwise order
  requires nonnegative factors, and scaling contributes one factor per
  entry. The binomial proof uses the induction in `Commute.add_pow`
  and converts the coefficients to factorial quotients.
- `FormalSeries m` retains the integer domain. `Prefix a k` has **k**
  terms, including the empty prefix at zero. `PartialAt` at label `m+j`
  has `j+1` terms. `OrderedLabelBridge` relates the two limits; `SumsTo`
  is an ordered limit, and `SeriesValue` requires convergence. Tail
  windows include both endpoints and are empty for reversed endpoints.
  `Conditional` includes `Absolute`; `OnlyConditional` excludes it.
  The alternating sign uses the label `m+i`, not just the offset `i`.
- `PositiveSumBridge` identifies ordered and unordered sums for
  nonnegative terms. Condensation samples offset `2^k−1` of a one-based
  series, with the condensed series starting at zero. The threshold
  argument for positive **rational** exponents compares `1−q` with zero
  using Chapter 5, without logarithms.
- Rearrangements use permutations of offsets. Absolute convergence
  controls extra indices by a finite magnitude tail. Example 7.4.4
  instead compares pairs with triples, including both leftover prefix
  lengths. The greedy permutation selects the least unused index of
  the requested sign, assigning zeros to the nonnegative side. Its
  target is constant for a prescribed sum and grows with the negative
  mass used for the divergent example.
- `LabelledRoots` discards only labels below one. At offset `i` of
  the retained tail the degree is `i+(m-1).toNat+1`, the original
  positive integer label. Root and ratio envelopes are in `EReal`;
  comparisons use finite separators. Ratios of magnitudes require
  nonzero terms. Exercise 7.5.2 allows **real** exponents and `x = 0`;
  the harmonic and reciprocal-square examples settle equality cases.

## Chapter 8

- `Enumerable X` means `Nonempty (ℕ ≃ X)`, starting at zero. `Countable X`
  includes finite carriers. An increasing enumeration of a natural subset
  selects the least unused point; `ReducedFractionList` uses Mathlib's
  denumerable coding of reduced rationals, not the many-to-one quotient map.
- `ListAbsolute` is Chapter 7 absolute convergence after some bijective
  listing. `FamilyAbsolute` bounds absolute sums over finite selections.
  Both have bridges to `Summable`, the former on denumerable domains.
  `SupportTotal` agrees with `tsum`, including on finite or empty support.
  The array interchange theorem assumes joint summability.
- For a merely conditional series the Chapter 7 greedy permutation consumes
  the least unused index of the requested sign. Zero is nonnegative; ties
  choose a negative term. Infinite endpoints concern prefix limits in
  `EReal` or divergence of each fixed tail, not real-valued infinite sums.
- Decimal coding starts at `10^0`; later digits weigh at most one ninth
  of the deciding place. The nested-set comparison takes the largest
  set as the ambient type and shifts only the iterated difference layers.
  The continuum hypothesis is stated, not assumed. Relative independence
  from formal set theories is distinct from these object-level claims.
- Selection, transversals, sections, Zorn, maximal chains, well ordering
  and disjoint packings are propositions at a common universe level.
  The implications take the principle used as an argument; this is not
  a formalization of independence in ZF. Unique minima or singleton fibers
  specify the choices in the reverse directions. A section of a surjection
  is stronger data than an arbitrary injection in the opposite direction.
  The supremum approximation uses the closed band at label `k+1`.
- `TotalSubset` is a chain in the ambient partial order. `WellChain`
  uses least elements, equivalent to minimal elements on a chain.
  `Good` pieces share the same root and strict-bound selector. The union
  argument uses induction at common endpoints. In Exercise 8.5.19 a
  `Piece` has its own carrier and comparison, false outside that carrier;
  end extension preserves whole lower columns, equivalently equality
  or restriction before the first new point.

## Chapter 9: Continuous functions on the real line

- Intervals with extended endpoints are sets of `EReal`. Images under
  `Real.toEReal` distinguish an open infinite end from an included
  infinity. Ordinary closure and compactness are on `ℝ`. `AdherentTo`
  uses weak distance bounds; `AdherenceBridge` identifies it with
  closure membership. `Cluster` deletes the center first.
- Real functions use ambient maps and explicit subsets. `AmbientExtension`
  extends a subtype function and proves independence of the extension
  for relative limits. Codomain restrictions use a range proof. Quotient
  rules retain nonvanishing on the domain as well as at the limit.
- `HasValue E f x L` requires adherence and tests **all** of `E` near
  `x`, including `x` when present. Strict input and weak output bounds
  give `Tendsto f (𝓝[E] x) (𝓝 L)`. The two sides intersect with strict
  rays. `DiscontinuousIn` requires membership; a deleted singularity
  can instead preclude any continuous extension. Relative upper and
  lower limits lie in `EReal` and are attained as sequential envelopes.
- The extremum and crossing arguments use real suprema with nonempty,
  bounded-above sets. Monotonicity allows either direction; strict
  monotonicity excludes ties. Inverses act on the actual image interval.
  Exercise 9.8.5 uses an equivalence from `ℕ` to `ℚ`, gives the first
  atom weight one, and sums strictly to the left. The weight threshold
  at index `n` includes that index. Absolute summability justifies
  reindexing and the geometric error bound.
- `CommonRadius` has weak input and output inequalities. Equivalent
  sequences on integer labels from `m` pass to natural offsets; the
  difference lemma starts at one, the pair criterion at zero. The
  latter uses direct tolerance selection, without the difference lemma.
  The Cauchy and boundary arguments do not require a limit in the domain.
- Infinite adherence is unboundedness in the specified direction.
  The restricted tail filters `atTop ⊓ 𝓟 X` and `atBot ⊓ 𝓟 X` must be
  nontrivial. Natural floor extends a zero-based stream to the line;
  only the natural inputs are tested for the limit comparison.

## Chapter 10: Differentiation of functions

- `HasSlope X f x L` uses Chapter 9's `HasValue` on `X \ {x}` and
  requires `x ∈ X`. `RelativeDerivativeBridge` identifies it with
  `HasDerivWithinAt` **plus** membership and accumulation. `SlopeValue`
  needs a proof of existence. `DomainDifferentiable` tests only accumulating
  members; continuity on the domain still includes isolated members.
  Newton's error and input bounds are both weak, including at the center.
  The chain proof fills the outer secant at its center, so even repeated
  returns to that point cause no division by zero.
- Local extrema include membership and are equivalent to Chapter 9
  extrema on an intersected open window. Stationarity uses interior
  points. Rolle requires continuity at both ends but derivatives only
  inside. Subsegment arguments transport derivatives by restriction
  and uniqueness. The monotonicity results use no integration.
- Inverses retain both mapping directions and both identities. The
  inverse theorem proves image accumulation, not just convergence of
  inverse secants conditional on a stream. The streams on PDF 280 and
  282–283 use offset `j : ℕ` for source label `j+1`.
- Natural powers include the constant degree zero with natural subtraction.
  Negative exponents use `ℤ` off zero. On positive bases use the Chapter 5
  rational and Chapter 6 real power bridges to `Real.rpow`. First invert
  a positive integral power; then compose the denominator root with the
  signed numerator power. Rational bounds on both sides of a real exponent
  squeeze the secant at one. Rescaling proves the general real power rule.
- The first quotient limit uses a deleted relative window with a proof
  of nonvanishing. In the second, `F` and `G` are specified by `HasSlope`
  throughout the closed segment. Rolle on the hull of the common zero
  and each input supplies intermediate witnesses, for either orientation
  and for a two-sided limit. The oscillatory example uses the zero filling
  and separately proves failure of even the right derivative-ratio limit.

## Chapter 11

- `Box I` combines two bounds with `Set.OrdConnected`; `Edges I a b`
  records the open interior and closed hull without fixing endpoint
  membership. `Part I P` uses a finite set of intervals, with containment
  and unique coverage. Points and the empty cell are allowed. Refinement
  is cell containment for partitions of the same interval.
- Functions are total representatives restricted by membership. `Flat`
  records cellwise constants, `PC` an adapted partition. `total` samples
  one point in each nonempty cell; `cellValue` removes the choice, even
  on an empty cell. The common refinement proves partition independence
  for signed increments before any order assumption on the integrator.
- `inc α I` is the difference of the integrator at the two extreme
  endpoints, not the mass of a half-open set under a measure. Its value
  is zero for a point or the empty set. When an endpoint is omitted,
  supply the integrator there too; agreement on the hull makes extensions
  immaterial. `PositiveOn` tests all interval increments and is equivalent
  to monotonicity on the hull. Ordinary length uses the identity map.
- `Has α I f t` requires boundedness and the common value `t` of the
  supremum of minorizing step integrals and infimum of majorizing ones.
  `RI` specializes the integrator to the identity. Partition sums use
  only nonempty cells; their extrema are proved equivalent to the step
  envelopes. No measure-theoretic interval integral is substituted.
  A uniform mesh controls distances by ordinary length, but errors
  sum with the chosen increments, including for discontinuous weights.
- `finiteArea` bounds all positive real cutoffs. The integral test
  samples at naturals starting at zero; the real power series shifts by
  one. Dyadic estimates apply the integral test without changing order.
  Natural spikes and their complement separately refute the two
  implications without monotonicity.
- `primitive a f` uses closed initial segments; a shared endpoint has
  zero integral. `Antiderivative` uses Chapter 10's punctured `HasSlope`
  at every member. For an increasing integrand the primitive's side
  derivatives are the supremum on the strict left and infimum on the
  strict right. Only an interior point tests both sides. The second
  fundamental theorem applies mean value on each cell's closed hull.
- Substitution pulls cells back within the source segment. Surjectivity
  and continuity at closure points recover the target widths even on
  flat fibers. Reflection preserves ordinary integrals. For decreasing
  substitution the derivative factor retains its sign: the result is
  minus the integral on the target interval in increasing order.

## Appendix A: Mathematical logic

- `Statement` is `Prop`. The small arithmetic token fragment distinguishes
  a failed parse from a parsed false equation. A quotient with zero
  denominator has no book value, even though Lean's field division is
  total. Shape checking and a real sine range obstruction give the other
  domain failures. A grade fixed by numerical complementation in Remark
  A.1.2 is not a third truth value in Lean.
- An open statement is a predicate on assignments, not a closed claim.
  Its truth may vary or be constant. Binary case splitting on finitely
  many propositional inputs is distinct from varying the objects to
  which predicates apply. Informal examples use propositional parameters,
  not assumptions about empirical facts. In A.3 the schematic intermediate
  arrows and case split are explicit premises, not unqualified assertions
  about arbitrary propositions.
- In Proposition A.3.3 offset `i` represents `n = i + 1`. Positivity
  licenses each division. Chapter 7's consecutive-integer ratio limit
  and ratio test prove convergence of the **ordered** series. The two
  proofs of Proposition A.6.2 use Chapter 10's chord slope on `[0,x]`;
  the radius `π/3` is independent of both `x` and the intermediate point.
- A universal move is the opponent's and an existential move the prover's.
  A response may depend on preceding moves only. The root response uses
  Chapter 5's positive root. Negation changes the binder: in the cosine
  and quadratic examples distinguish the rule from coincidental truth
  values of other sentences about the same fixed functions.
- Use ordinary equality on the intended carrier. Decimal nines reuse
  Chapter 5's real class. A proposed new equivalence is equality on
  `Quotient`; operations and predicates must respect representatives to
  descend. On integers, equality modulo ten is the **least** equivalence
  compatible with translations and scalings that identifies 12 and 2.
  Arbitrary functions in the substitution rule act on the new carrier,
  not on unreduced integer representatives.

## Appendix B: The decimal system

- `Digit` is `Fin (Nat.succ 9)`. `PositiveWord` stores a top index `n`
  and natural place values below ten. Place zero is units, place `n`
  must be nonzero, and every higher place is zero. The positional sum
  equals `Nat.ofDigits` on the units-first list. Chapter 2's division
  and strong induction from one give existence and uniqueness. With
  an extra zero symbol, evaluation is a bijection onto `ℕ`.
- `Carry a b 0 = 0`. Each column consumes the incoming carry and sends
  zero or one; prefix balance includes its outgoing carry. The last
  nonzero place is the larger input top or one place higher. Long
  multiplication adds shifted rows, allowing zero rows. Integer words
  have one zero and signed positive words; a rational ratio requires
  a nonzero denominator.
- `RealDecimal` keeps the sign even when the magnitude is zero.
  `Mantissa.whole` stores the natural part via the bijection above.
  `frac k` has place label `−(k+1)`. `DescendingTerms` starts at the
  highest place on the left. Reversing the finite whole part and using
  Chapter 7's ordered prefix criterion gives the signed series value.
  The fractional `tsum` is justified by geometric comparison and the
  nonnegative-series bridge. `cut d n` includes exactly `n` fractional
  digits; `rationalCut d 0` starts at one digit, not the whole part.
- `Cell false` closes the lower endpoint and `Cell true` the upper.
  The second convention requires positive magnitude. Every spelling
  satisfies one fixed convention at all scales. An endpoint hit forces
  the subsequent digits to be all zeros or all nines. Termination uses
  the printed integer quotient `n / 10^(-m)` with both integers signed;
  equivalently the magnitude is `a * 10^(-k)` for natural `a,k`.
  Nonzero terminating reals have two different endpoint spellings;
  zero has the two signs of the same all-zero digits.
- Exercise B.2.4 puts membership of zero at units and that of `k+1`
  at fractional offset `k`. With only zeros and ones, no upper endpoint
  is possible. This recovers the subset by uniqueness for the lower
  convention, independently of the earlier real uncountability result.

**Lean was not run and the proofs remain unverified.**
