# Domain audit and explicit corrections

Reviewed 2026-12-10 against the local source. A resolved source issue means the
formalization contract is settled; it does not mean the corresponding theorem
has been proved. The original numbering and source locations remain intact.

## Empty metric spaces remain valid

The definition on printed 68 (PDF 82, lines 8-14) imposes four conditions on
distances and no nonemptiness condition. Example 2 on that page allows any
subspace. Nothing here justifies excluding the empty set globally. Its metric
axioms, sequential completeness, and sequential compactness hold vacuously.

Use the nonnegative extended-real convention `diam(empty) = 0`. This is an
explicit completion of the diameter convention on printed 69 (PDF 83,
lines 21-25), where the supremum of an empty family is not specified. Finite
diameter can alternatively be expressed as the existence of a finite upper
bound for all pairwise distances, including the empty case. Do not use a real
supremum without its necessary nonempty and bounded hypotheses.

## Theorems 68 and 69: attainment

Printed 99-100, PDF 113 lines 38-45 and PDF 114 lines 11-12; images checked.

- Theorem 68: every compact metric space has finite diameter. If the space is
  nonempty, two points attain that diameter. The numbered declaration should
  preserve both clauses, with nonemptiness required only for attainment.
- Theorem 69: a continuous real function on a compact metric space is bounded.
  If the domain is nonempty, there are points of global minimum and maximum.
  Again retain unconditional boundedness and conditional attainment.

Counterexample to unconditional attainment: the unique real-valued function
on the empty compact space has no argument at which to attain an extremum;
the space also has no pair of points. This is a genuine omitted hypothesis,
not an OCR error. The proof of Theorem 68 starts by choosing pairs of points.
The preceding assertion on PDF 114 lines 7-8 that a closed bounded-above real
set contains its supremum likewise requires nonemptiness.

## Theorem 76: product equivalences

Printed 107, PDF 121 lines 30-33; image checked. The product uses the maximum
metric specified on PDF 120 lines 21-25.

For **nonempty X and nonempty Y**, retain each of the five printed
equivalences: completeness, compactness, separability, precompactness, and
finite diameter of `X × Y` iff the property holds for both factors. Record
forward construction results without nonemptiness where they remain valid.
More generally, for each of these five properties P the all-domain statement is
`P(X × Y) iff X is empty or Y is empty or (P(X) and P(Y))`.

Why both factors matter: an empty factor makes the product empty, hence gives
all five properties regardless of the other factor. Examples of a failing
other factor are the open unit interval for completeness, the real line for
compactness and boundedness, an infinite uniformly discrete space for
precompactness, and an uncountable uniformly discrete space for separability.
Nonempty factors permit coordinate slices and the projection arguments.

## Theorem 77: contraction fixed point

Printed 108-109, PDF 122 lines 19-22 and 30-31, PDF 123 lines 3-9; PDF 122
image checked, continuation text checked.

Require a **nonempty** complete metric space. Preserve the printed hypothesis
that there is a real `k < 1` bounding distances by `k` times the original
distance; do not silently strengthen it to `0 <= k`. Since distances are
nonnegative, `q = max(k, 0)` also bounds the contraction and satisfies
`0 <= q < 1`. This supplies a valid constant for geometric estimates, including
the singleton case with negative k. The empty space's unique self-map satisfies
the contraction bound for k = 0 but has no fixed point. The printed proof's
choice of an initial point makes the omitted nonemptiness explicit.

## Theorem 79: second category

Printed 111-112, PDF 125 lines 42-44 and PDF 126 lines 15-26; PDF 126 image
checked and definition text checked.

Require a **nonempty** complete metric space to conclude that the entire space
is of second category in itself. The empty space is a countable union of empty
nowhere dense sets, hence is of first category under the printed definition.
The stronger open-set formulation is that every nonempty open subset of a
complete metric space is not meagre in that space. Do not confuse this with
the assertion that a space is Baire: the empty space is a Baire space, so that
property alone would not reproduce the printed second-category conclusion.

## Opening set theory

Complementation on printed 6 is relative to a specified set U, with A and B
included in U. These inclusion hypotheses must remain visible for double
complementation and union with the complement. Arbitrary intersections need
an ambient type (or set) even for an empty index family. No universal set of
all sets is introduced. Exercise 8(c,d) uses a fixed U; when the index set is
empty, its intersection must be taken inside U for the De Morgan laws to hold.

These decisions resolve the recorded metric nonemptiness issue and the opening
complement conventions. They are not a declaration that every domain issue in
the remaining book has been discovered or resolved.

## Section 1.3: empty subsets in orders and lattices

Images PDF 23-28 were checked. Keep partial orders and binary lattices valid on
empty carriers. A complete lattice, however, must supply extrema for the empty
subset as well and therefore has both a bottom and a top.

- PDF 24 lines 18-21: a finite chain has a smallest member only if nonempty.
  The order-isomorphism with an n-element standard chain still covers n = 0.
- PDF 26 lines 34-35: binary joins and meets give bounds for every **nonempty**
  finite subset. They do not give endpoints for the empty subset. For example,
  the integers form a lattice but have neither a bottom nor a top.
- Exercise 2, PDF 27 lines 29-30: replace every subset with every **nonempty**
  subset. The empty subset cannot have a member serving as its greatest or
  least member; taking the literal wording would make the hypothesis impossible
  and the exercise vacuous. The meaningful conclusion remains a finite chain,
  including the empty carrier as a possible finite chain.
- Exercises 11-12, PDF 28 lines 8-17: conditional completeness concerns
  **nonempty** bounded subsets. The literal Exercise 11 is false if empty
  subsets are included: the naturally ordered natural numbers have a supremum
  for every bounded subset (including supremum 0 of the empty set), but the
  empty subset has no infimum because there is no greatest natural number.
  The nonempty convention also matches the real-line usage later in the book.
- Exercise 10, PDF 28 lines 3-6: its hypothesis that every subset has a supremum
  can be retained literally. It implies a bottom from the empty supremum, so
  the separately stated bottom hypothesis is redundant, not inconsistent.
  Preserve that hypothesis in the numbered exercise; a stronger helper may
  prove the result without it.

Finite classifications and representation statements are understood up to
order isomorphism. The infinite Boolean representation on PDF 27 preserves
binary/finite unions and intersections; demanding arbitrary-union closure
would falsely strengthen it. The one-element Boolean algebra is allowed.

## Section 1.4: periods, empty families and empty domains

Images PDF 28-32 were checked on 2026-12-11.

- Exercises 7-8 (PDF 31): use positive iteration counts. The zeroth iterate
  is the identity for every map; the constant map on Bool disproves a
  bijectivity conclusion if zero return times are permitted.
- Exercise 11 (PDF 32): arbitrary unions and preimage intersections retain
  empty indexing, as does the image-intersection inclusion. Equality of image
  and intersection of images follows from injectivity for a nonempty family.
  With empty indexing it also requires surjectivity: the injection from Unit
  into Bool has a singleton range, whereas the empty intersection in Bool is
  all of Bool. Bijectivity permits equality for every index type.
- Exercise 18(b) (PDF 32): require a nonempty domain. The unique map on the
  empty type satisfies the absorption premise but has no possible constant
  value. Part (a) already supplies its constant value explicitly.

These are statement corrections, not additional exclusions of empty domains
from the function formalization.

## Section 1.5: partitions and informal relation examples

PDF images 33–34 were reviewed. Partition blocks are nonempty, as in
Mathlib `Setoid.IsPartition`; otherwise adjoining the empty block destroys
the uniqueness in Exercise 5 (even for the identity on a singleton).
The empty ambient type still has its empty partition. The definition of an
indecomposable invariant set itself allows the empty set; nonemptiness is
imposed by membership in a partition, not on all invariant sets.

Exercise 1's inclusion relation is not symmetric when the base is nonempty
(the empty set and a singleton witness this). For the empty base it is
symmetric, so this hypothesis is explicit. Integer greater-than needs no
correction. The five informal kinship/friendship labels have no defined
predicates in the source; their interpretation limits are recorded in the
section audit, rather than silently imposing invented social definitions.

## Section 2.1: algebraic witnesses and degenerate dense orders

PDF images 35–41 were checked. Algebraic numbers require a nonzero
polynomial witness; otherwise the zero polynomial makes every real algebraic
and invalidates the finite-roots step in Theorem 4. Mathlib IsAlgebraic
already requires this. Theorem 1 permits empty sets without enumerating an
empty member of the family.

Exercises 6–9 use order density, which holds vacuously on empty and singleton
orders. Exercise 6 needs both chains nonempty: the empty order and the
rationals have no endpoints and are dense, but are not isomorphic. Exercise 7
needs a nontrivial order for its four-type classification; the empty and
singleton orders are additional possibilities otherwise. Exercise 9 likewise
needs nontriviality: a singleton is conditionally complete and dense but
countable. Its proof only requires suprema of nonempty bounded countable
sets, and the formal statement retains that weaker hypothesis.

## Section 2.6: finite exponent zero and transposed cardinal labels

PDF images 58–62 were checked. Exercise 2 and the finite-exponent column
of Exercise 5 need a positive finite exponent. For example, aleph zero to
exponent zero is one, not aleph zero. The section initially excludes zero
cardinals; the formal statements make this restriction explicit where needed.
Mathlib's exponentiation itself is retained for all cardinals.

Exercise 11 on PDF 62 literally assigns d to E and e to D, then assumes
e infinite and e≥d while asserting d^e surjections E onto D. With E a
singleton and D the naturals, its assumptions hold and the asserted number
is one, but no such surjection exists. The letters are transposed: the
correct statement has infinite domain E of cardinal e, codomain D of
cardinal d≤e, and counts surjections by d^e. This also handles empty D
correctly (both sides zero when E is infinite).

## Section 3.1: nonempty subsets and collections

The DCC remark (PDF 64, lines 17–20) needs “every nonempty subset”; the empty subset has no minimal element. Exercise 8 (PDF 68, lines 41–43) needs a nonempty collection C: C = ∅ satisfies the ascending-union condition vacuously but has no maximal member. Exercise 11 (PDF 69, lines 12–15) must quantify nonempty subsets: ∅ has neither a top nor a bottom. These corrections are explicit in the formal statements.

Theorem 22 remains valid on an empty type, although its proof using nonempty subsets must treat that case separately. Mathlib handles it. PDF 67 line 6 should cite Theorem 19, not 18. An ideal here is IsLowerSet, not Mathlib’s directed Order.Ideal.

## Section 3.2: ordinal conventions and universes

The displayed 2ω, 3ω, etc. mean successive copies of the natural order; Mathlib writes ω * 2, ω * 3. The source explicitly calls an ordinal countable when its cardinal is exactly ℵ₀ (PDF 70, lines 38–39); the formal predicate preserves this and does not silently include finite ordinals.

The limit-cardinal definition (PDF 71, lines 25–26) needs positivity for its statement that ℵ₀ is first: zero has no immediate predecessor too. Use IsSuccLimit, which excludes zero. Burali–Forti is formalized as the failure of Small.{u} Ordinal.{u}; the type of all universe-u ordinals lives in a larger universe. Theorem 24 therefore includes the corresponding lift in the order type of Iio.

## Section 3.3: empty chains and choice formulations

Both numbered lemmas quantify every chain, including the empty chain. Their existential LUB hypothesis therefore already implies a nonempty carrier. Tower admissibility includes the empty-chain LUB. Exercise 5 handles empty types explicitly. Exercise 6 constructs its selector from the assumed inner inverse on tagged sets and elements. The equivalences of choice principles are theorems in Lean’s classical foundations, not claims of independence or elimination of Classical.choice.

## Section 4.1: supremum, derivatives, and empty sets

The opening real conditional-completeness statement requires nonempty sets: the empty real set has no real least upper or greatest lower bound. Unbounded suprema use EReal; real sSup is not infinity. The diameter is Metric.ediam, including zero on the empty set. Exercise 8 assumes differentiability of f and its derivative, making existence of the second derivative explicit rather than relying on Lean’s totalized deriv. Exercises 15 and 18 retain the empty-set cases.

## Section 4.3

The book defines connectedness by absence of nontrivial clopen sets, allowing the empty space. This is Mathlib `PreconnectedSpace`, with an explicit clopen bridge. Set distance in Exercise 10 is an extended nonnegative infimum: the empty infimum is infinity. A real-valued totalized empty infimum would give zero distance to the empty set and make the singleton/closure equivalence false. No nonemptiness assumptions are needed with the extended convention. The three sequences are indexed from zero. Closedness of balls, spheres and annuli holds for arbitrary radii.

## Section 4.4

Exercise 3 describes distance from a set as a real-valued infimum. For the empty set, the extended infimum is infinity and is not real-valued. The real-infimum statement therefore requires the set to be nonempty, explicitly recorded in Lean. Mathlib real infDist totalizes the empty case as zero; that convention is not silently substituted for the source infimum. Exercise 4 still permits the empty closed set. Exercise 1 assumes only that images of convergent sequences converge somewhere; preservation of the correct limit is derived by interleaving the original sequence with its limit. Empty metric spaces and covers remain allowed.

## Section 5.1: completeness and completion

PDF images 98–108 were reviewed. Empty metric spaces remain allowed. Theorem 50 uses extended diameters tending to zero; early sets need not be bounded. Its nonempty-set assumptions are present in the source. Theorem 56 explicitly fixes a basepoint, but Theorem 57 applies also to the empty space via the canonical completion. Theorem 53 compares arbitrary complete spaces with isometric dense embeddings, not merely the canonical construction.

Exercise 9 retains the nonempty-set hypothesis needed by the source real infimum (as in Section 4.4 Exercise 3). Exercise 13 explicitly assumes differentiability as well as a bounded derivative; Mathlib's totalized derivative alone would not express the source hypothesis. Exercise 16 includes both empty and full open subspaces, without applying the hint's reciprocal distance to an empty complement. Exercise 17 uses metric betweenness, not convexity in a vector space.

The forward reference at PDF 106:39 to Appendix 1 Example 10 needs a terminology correction: completing the integers with the stated p-adic metric gives p-adic integers, not the entire p-adic field. The completion examples (including the integral metrics in Examples 9(b,c)) remain inventoried and explicitly linked to the Appendix 1 audit in issue `section5-1-appendix-completions`; they are not counted as verified.

## Section 5.2: separability and cardinality

PDF images 108–112 were inspected. Empty spaces remain permitted. Theorem 58 uses an arbitrary dense set; its rational-ball basis does not require that set to be countable. Theorem 61's countable-exception conclusion holds even if the ambient space is countable.

Exercise 5 must require a nonempty family: the empty collection is vacuously closed under descending sequence intersections and contains no minimal member. Exercise 4 is stated for a collection of sets, allowing the empty set once; a family indexed with repetitions would require nonempty members to infer countability of its index set.

Exercise 8, as printed, is false when CH fails. A discrete space of cardinality aleph one is complete, and if aleph one is strictly less than the continuum its cardinality contradicts the claimed lower bound. The corrected statement explicitly assumes CH; the failure-of-CH counterexample is also retained. No separability assumption is silently added. Theorem 62 itself correctly assumes separability and is unaffected.

Exercise 10 quantifies over all countable subfamilies, including the empty one. Their intersection is the whole ambient space; this convention preserves the equivalence for the empty space without an extra nonemptiness assumption.

## Section 5.3: compactness

PDF images 112–119 were inspected. Empty spaces remain allowed. Theorems 68 and 69 separate unconditional diameter finiteness/boundedness from attainment under nonemptiness. The closed real set containing its supremum and Exercise 6 maximum attainment likewise need nonemptiness.

Theorem 75 needs a nonempty open cover under the printed Lebesgue-number definition: the empty cover covers the empty space, but no cover member contains its empty subset (whose diameter is zero). A nonempty cover handles this while leaving empty spaces allowed.

Exercise 4(b) incorrectly asks for failure of the “only if” direction without compactness. Uniform convergence to a continuous function implies the diagonal limit on any metric space. The converse fails on discrete naturals: the moving singleton indicators converge along every convergent sequence but not uniformly. Both the equivalence and this corrected counterexample are retained.

Exercise 10 needs a nonempty family of functions. On the empty space the empty family satisfies multiplication closure and the local condition vacuously but has no zero function. For nonempty spaces, the local condition already forces the family nonempty.

Theorem 72 includes the empty finite subfamily. Theorem 74(e) quantifies every positive epsilon; its (c)-to-(d) proof needs balls of radius epsilon/3, since epsilon/2 gives only a non-strict diameter bound. Exercise 5 retains extended set distance, so empty sets have infinite distance and satisfy positivity.

## Section 6.1: products

PDF images 120–122 were inspected. The established nonempty-factor correction to Theorem 76 also applies to its finite-product extension. The empty indexed product is a singleton, so an empty finite index set remains permitted. Empty spaces are allowed in the projection and closed-graph exercises.

The diameter exception in the introductory uniform-equivalence discussion includes finiteness of diameter: the naturals with their usual metric and with the discrete distance one are uniformly equivalent, but only the latter is bounded. The other four listed properties are invariant under uniform equivalence.

Exercise 3(c) is interpreted as asking whether the compact codomain hypothesis in part (b) is needed. The marked-over letter in the page image is not a separate instruction or an additional hypothesis.

## Section 6.2: fixed points and the ODE application

PDF images 122–125 were inspected. Theorem 77 and Exercises 1(c), 2 and 3 require nonempty spaces. Theorem 77 retains the real hypothesis k<1, even for negative k, using max(k,0) for the nonnegative Mathlib contraction constant.

The image of printed page 109 says AK<1, despite the cached transcription AL<1. The correct contraction condition is AL<1; AK<=B controls the self-map. Page 110 also uses K in place of L in its difference estimate and contraction factor. Equation (26) fails for x<0 because its right side is an oriented integral of a nonnegative function. The formal estimates use an absolute integral or the unordered interval, giving the factor |x|L and then AL.

The ODE theorem concerns solutions staying inside the specified rectangle. Endpoint derivatives are taken within the interval, since no extension of the field beyond the rectangle is assumed. Both the differential and integral formulations are retained.

## Section 6.3: category and Mazur's game

PDF images 125–128 were inspected, including the blank page 128. Theorem 79 requires a nonempty complete space and asserts that its whole space is not meagre. Ball criteria use strictly positive radii. Isolation means isolation in the ambient space. The rational and convergent-sequence examples are interpreted in the relative topology of [0,1].

Mazur's game as printed permits degenerate intervals: the first player with target {x} can choose [x,x], after which every legal nested interval and the outcome equal x. This refutes the stated meagre-target strategy claim. The corrected game requires every move to have positive length, as well as the printed upper length bound. Its response strategy avoids successive nowhere dense pieces, and nested intervals of shrinking length still determine a unique point.

## Appendix 1: norms, completions and arc distance

PDF images 131–135 were inspected. All finite-dimensional examples permit dimension zero, and all bounded-function examples permit an empty domain; the relevant supremum is then zero. Integral norms on continuous functions use volume on [0,1], whose full support ensures injectivity into Lp.

Example 10 explicitly uses 2^(-v_p(a)) for every prime p, not the conventional p^(-v_p(a)). This normalization must be preserved. Since the starting set is Z, its completion is the p-adic integers with the corresponding normalization, not the full p-adic field. The Section 5.1 completion discussion is retained for proof here.

The passage from (31) to an infinite inner product needs absolute summability: bounded signed partial sums alone need not converge. The formal statement includes absolute summability. Example 13 uses shortest-arc distance, represented by AddCircle of period 2*pi, rather than the Euclidean chord metric. Its antipodal quotient has period pi.

## Appendix 2: ideals and reduced primary groups

PDF images 136–140 were inspected. The initial ring definition does not assume a unit. The printed ideal conditions are insufficient: the empty subset is closed under the two stated operations, and the nonnegative integers are closed under addition and absorption in the zero-multiplication integer ring but not additive inverses. Use Mathlib TwoSidedIdeal, with its additive subgroup requirements.

Basis statements include zero vector spaces. Maximal-extension statements assume the starting ideal or subgroup is proper. The transfinite p-power filtration starts at the whole group at ordinal zero; its successor rule does not apply to zero. Ulm classification retains the source assumption that the stabilized subgroup is zero, namely reduced p-primary groups. Without it, a nonzero divisible primary group and the zero group both have all Ulm invariants zero, so simply discarding the divisible component is not a harmless isomorphism-preserving normalization.

## Appendix 3: topology conventions

PDF images 141–146 were inspected (146 is blank). The printed connectedness condition allows the empty space; use Mathlib PreconnectedSpace, with ConnectedSpace reserved for nonempty spaces. An isometry need not be surjective (the inclusion of a singleton into a two-point metric space is a counterexample), so the homeomorphism statement explicitly requires bijectivity.

The equivalence between countable compactness and every infinite subset having an ordinary accumulation point requires T1. Without it, a countably infinite discrete family of indiscrete two-point fibers has the latter property (the partner of any selected point is an accumulation point) but its countable cover by fibers has no finite subcover. Compactness and normality otherwise do not acquire unstated separation hypotheses. Product metrizability keeps nontrivial factors and permits an empty index type.

## Appendix 2: scope of the failure without countability

PDF page 140, lines 14–16 assert that countability cannot be dropped from
Ulm classification. This means a pair of reduced primary groups with equal
invariants and no isomorphism, with at least one group uncountable. The
previous review unnecessarily requested two uncountable groups. A countable
direct sum and the uncountable primary product both have zero filtration
at omega. At finite height `n`, truncating a 2-torsion element after
coordinate `n` discards a multiple of `2^(n+1)` in the primary product.
Thus inclusion is onto on invariant quotients. It is injective there too:
truncating to the support of a finite sequence preserves its filtration
membership and fixes the sequence.
