# Representation requirements

Sections 1.1-1.2 now use `SetOf α := α → Prop`, with α universe-polymorphic
and possibly empty. Membership is predicate application; inclusion is implication
at every element; equality is ordinary function equality. The extensionality
theorem proves that this equality agrees with equality of members in both
directions. Powersets are predicates on `SetOf α`, not a universal set of all sets.
Mixed-depth finite-set examples in Exercise 1.1.3 are not implemented yet; they
will need a common carrier for finite nested sets rather than an invalid
identification of objects of different types.

All implemented source declarations have direct PascalCase abbrev aliases,
including unnumbered items. Displayed equation labels retain their numbers and
prime suffixes. These are not the book's globally numbered theorems.

Relative complement is `U x ∧ not A x`. Double complementation and complement
partition retain the hypothesis that A is included in U. The binary De Morgan
laws hold even without inclusion hypotheses and are proved in this stronger
form, which includes the book's stated cases. Indexed intersections may be
empty; Exercise 8(c,d) explicitly restricts them to U. This avoids accidentally
asserting that an intersection over no indices is U when its ambient type is
larger than U.

The remaining constraints below guide future chapters; no unimplemented
equivalence is claimed verified.

Preserve Kaplansky's inclusive meaning of the subset symbol. Distinguish
membership, inclusion, proper inclusion, and equality. A typed predicate model
of sets can represent Chapter 1's sets inside an ambient universe, but nested
sets, powersets, and cardinal/ordinal constructions need explicit universe
accounting. No universal set of all sets may be silently introduced.

The real numbers are assumed background in the book. If mathlib is used, pin
a revision compatible with `leanprover/lean4:v4.32.1` and document equivalences
between its definitions and Kaplansky's definitions. In particular:

- Countable includes finite sets; check the empty case explicitly.
- A chain is a linearly ordered set. Its ordering is non-strict.
- Closed sets are introduced sequentially, and compactness through sequential
  and limit-point conditions. Prove the required bridges before substituting
  topological definitions.
- The function space in Theorem 55 carries a uniform metric on the bounded
  continuous functions described in its surrounding text.
- The product metric is the maximum of coordinate distances.
- The book's isometry terminology requires review of onto versus into.
- Rings in Appendix 2 do not automatically have a multiplicative identity.

Distinguish defining axioms of structures from globally assumed principles.
Zorn's lemma and choice must be recorded with their roles and dependencies;
do not add custom Lean axioms to discharge theorems. The compiler audit permits
only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. Explain
their use in implementations. The current axiom audit records `propext` for
predicate extensionality, `Quot.sound` through Lean's derivation of function
extensionality, and `Classical.choice` through classical propositional case
analysis and double-negation elimination. No custom axioms or proof placeholders
are permitted. Elementary constructive laws use direct logical proofs.

## Partial orders and lattices

`PartialOrderData` carries a relation and its three defining properties. These
are structure fields, not globally assumed axioms. `lattice` follows the source
existential definition: every pair has both bounds. `LatticeOperations` records
chosen joins and meets with their universal properties. `latticeIffOperations`
proves equivalence, using classical choice in one direction. Distributive,
complemented, Boolean and complete lattices preserve the book's meaning,
including the one-element Boolean algebra.

The powerset order is on the actual subtype of predicates included in A.
Its arbitrary supremum is union; its arbitrary infimum is intersection inside
A. Both are constructed with proofs of their universal properties. No
completeness, distributivity or complement result is assumed as an extra field
of the powerset example.

Finite nonempty sets are represented by a head and a finite list enumerating
the remaining members, with repetitions allowed. This is an explicit finite
enumeration, not an assumption of a bound or minimum. A finite nonempty carrier
uses an exhaustive enumeration of all elements. The bound and minimum
theorems are proved by induction on these lists. The finite-chain order-type theorem instead uses a duplicate-free exhaustive
list, so its length is the exact cardinality. Sorting this list with a classical
comparison yields an explicit bijection from `Fin n` that preserves and reflects
the order. The empty chain is included; labels 0,...,n-1 correspond to the book's
1,...,n by adding one. The two-element classification assumes two distinct elements exhaust the
carrier, constructs an order isomorphism to the natural or equality order on
`Fin 2`, and proves these representatives are not isomorphic. The three-element classification uses six Boolean off-diagonal comparisons
and a reflexive diagonal. Kernel-checked `decide` enumerates all 64 tables
and the 27 functions on three points, proving exhaustion by the five orders
in Figure 4 and pairwise non-isomorphism. An arbitrary partial order on `Fin 3`
is encoded using classical decidability; the final theorem transports the
result along an exhaustive bijection to any universe-polymorphic carrier.
No order axioms or classification assertions are assumed in that encoding.
Exercises 7 and 8 supply the four-element order and five-element lattice
classifications below.

Figure 6 is represented on `Fin 4`: 0 and 1 are the lower points, 2 and 3 the
upper points. Its order axioms and lack of a least upper bound are proved with
kernel-checked `decide`; no native evaluation axiom is used.

## Positive-integer examples

Exercises 3 and 4 use the subtype of natural numbers strictly greater than
zero. The usual order is numeric comparison; divisibility is a separate order.
Its meet and join are positive gcd and lcm with their universal properties.
Both original orders lack an upper bound for the whole carrier: any proposed
bound n is contradicted by n+1 (divisibility into positive n implies numeric
inequality). No completeness claim relies only on missing notation or structure.

Adjoining infinity uses `Option PositiveInteger`, with `none` above every
finite value. A subset with a finite upper bound has a least such bound by
strong induction on natural numbers; otherwise infinity is its supremum.
Exercise 10 supplies infima as well. This construction includes empty subsets
and has bottom 1, so no nonempty-subset restriction is added to completeness.

## Extrema criterion for finite chains

Exercise 2 uses `memberExtrema`: the greatest and least elements must belong
to the subset. The audited nonempty-subset hypothesis prevents the printed
empty-set omission from making the premise impossible. Least members make
the strict order well-founded, proved by considering the subset of elements
that are not accessible. Well-founded induction then constructs a finite list
for each principal lower set: its strict lower set is either empty or has a
greatest member with an already enumerated lower set. A greatest element of
the whole nonempty carrier gives an exhaustive list; the empty carrier gets
the empty list. Two-element subsets establish comparability. The conclusion
uses existence of a finite exhaustive list as the meaning of finite carrier.

## Finite-height antichain decomposition

Exercise 15 measures chain length in elements, using lists whose distinct
elements are pairwise strictly decreasing. The maximum-height hypothesis
consists of a bound on all such list lengths and an attained length n. The
carrier need not be finite. For each point, choose a longest chain starting
there and use its tail length as a rank in `Fin n`. Extending a chain proves
that ranks strictly increase with strict comparisons. Equal-rank fibers are
antichains, cover the carrier, and are disjoint.

Minimality is proved for arbitrary covers, even overlapping ones: choose a
cover index for each point; its values on a chain are distinct. A list counting
lemma bounds those values by the length of `List.finRange m`. Applying this
to a chain of attained length n gives n <= m. Height zero is allowed and
forces an empty carrier through the rank construction.

## Four-element order classification

Exercise 7 uses twelve Boolean off-diagonal entries and a reflexive diagonal.
All 4096 tables are considered. The generator selects representatives of the
219 labeled partial orders under relabeling, producing sixteen representatives.
The candidate isomorphisms are data, not trusted proofs: `fourTableCertificate`
checks every valid table in Lean's kernel. Further finite proofs establish
validity, pairwise non-isomorphism, and that precisely indices 13 (diamond)
and 15 (chain) satisfy the lattice definition. A transport proof handles any
carrier with an exhaustive bijection from `Fin 4`. No native evaluation axiom
is used.

[The sixteen Hasse diagrams](Section1_3/FourOrders.svg) use the same representative
indices and element labels as the Lean tables. Lines show immediate strict
comparisons, with larger elements higher on the page; crossings without a
circle are not vertices. The SVG was rendered and visually checked.

Run `python Kaplansky/SetTheoryAndMetricSpaces/tools/generate_four_orders.py`
from the repository root to regenerate the tables, certificate witnesses,
data and SVG. The script preserves the hand-written transport proof section.
Byte-for-byte regeneration was checked. Generated certificates must still
pass the Kaplansky build and axiom audit before being counted as verified.

## Five-element lattice classification

Exercise 8 uses the verified finite-subset bound theorem to obtain distinct
bottom and top elements. After labeling them 0 and 4, the remaining three
elements inherit a partial order. The three-element classification gives
exactly five possibilities, and adjoining the endpoints reconstructs every
comparison. Order isomorphisms preserve the endpoints; a finite kernel check
then proves pairwise distinction of the five representatives. The source
theorem handles an arbitrary carrier with an exhaustive bijection from Fin 5.

Explicit join and meet tables are generated and checked against all six
universal-property laws. Both distributive identities are then checked for
every triple. Exactly representative 0 (M3) and representative 1 (N5) fail;
the other three are distributive. For example, in M3 the triple (1,2,3)
violates meet-over-join, and in N5 the triple (2,1,3) violates that identity.
The [five Hasse diagrams](Section1_3/FiveLattices.svg) use the same labels.

Run `python Kaplansky/SetTheoryAndMetricSpaces/tools/generate_five_lattices.py`
from the repository root to regenerate operation tables and SVG, preserving
the hand-written source theorem. Byte-for-byte regeneration and visual
inspection were completed. Generated tables are untrusted inputs to the Lean
proofs; no custom or native-evaluation axioms are used.

## Infinite chain or antichain

Exercise 14 defines an infinite subset by the absence of a finite covering
list, matching the earlier finite-carrier convention. It does not assume
that the carrier is countable or that an enumeration is already available.
A pivot and an infinite relation class are chosen recursively inside nested
infinite subsets. Each later pivot avoids every earlier pivot, so the
resulting sequence is injective. One Boolean relation class occurs at
unboundedly many indices; choosing a strictly increasing subsequence produces
a homogeneous sequence. These choices use standard Classical.choice.

The relation used for the source theorem is comparability. Its homogeneous
sequence has either pairwise comparable or pairwise incomparable distinct
values. The range is proved infinite using the finite-list counting lemma,
and then shown to be a subchain or antichain in the original order. The
Ramsey argument is proved in Lean rather than imported as an assumption.

## Chain-cover bounds for Exercise 16

A chain cover is an indexed family of subchains covering the carrier; it may
initially overlap. An antichain list has pairwise incomparable elements, so
it has no repetitions. Choosing one covering-chain index per point assigns
distinct indices to the elements of any antichain. Finite list counting then
proves that the antichain cardinality is at most the number of cover classes.

The same choices refine a cover into disjoint subchains, each contained in its
original chain. An exhaustive finite list gives a singleton chain cover; the
least natural cover size therefore exists. Antichain lengths are bounded by
the exhaustive list length and include zero, so an attained maximum also
exists. These facts include the empty carrier and do not require a nonempty
cover class at every index. Equality of minimum cover size and maximum antichain size is proved by
the finite induction described below.

## Maximum-antichain decomposition

For a maximum antichain, every point lies below or above one of its members:
otherwise it could be prepended to give a larger antichain. Its lower and
upper hulls intersect exactly in the antichain itself. If a chain inside
the lower hull contains an antichain member, that member bounds the chain
above; the dual assertion holds for the upper hull. Thus two chains with
the same anchor, one in each hull, have a chain as their union.

A chain cover with exactly as many classes as an antichain has members can
be reindexed by those members. Choosing a covering-chain index gives an
injective self-map of Fin n; finite-list counting proves its surjectivity.
The joined-cover theorem takes the two hull covers as explicit hypotheses.
Their existence is supplied by the separate finite induction for Exercise 16.

## Finite Dilworth induction

Exercise 16 uses strong induction on the length of an exhaustive carrier list;
duplicate entries are harmless. Filtering that list into a proper subtype
strictly shortens it. A largest antichain exists by the earlier finite bound.
If some largest antichain has two proper hulls, induction provides covers of
both hulls, and the reindexing and joining lemmas give a cover of the carrier.

Otherwise, each largest antichain has a hull equal to the whole carrier. A
finite-order induction provides comparable minimal and maximal points. Their
one- or two-element chain meets every largest antichain, so removing it lowers
the width. Induction covers the complement with one fewer chain, and adding
back the removed chain completes the cover. The theorem also handles an empty
carrier and width zero. Disjoint refinement and the antichain lower bound
then give the numbered exercise, including minimality.

Only finiteness of the carrier is used in this induction. The separately
inventoried infinite finite-width extension is still unproved.

## Finite Boolean-algebra representation

The finite Boolean representation uses the existing partial-order, lattice,
and complemented distributive definitions. An atom is a nonzero element
with no smaller nonzero element. A finite-list minimality argument supplies
an atom below each nonzero element. If a is not below b, distributivity and
a complement of b show that a meets that complement nontrivially; an atom
below the meet separates a from b. Thus subsets of atoms reflect the order.

The map sends a to all atoms below a. Atoms are prime for finite joins, so
joining exactly a chosen subset of the finite atom set represents that subset.
This proves surjectivity onto the full powerset, rather than merely an
embedding into a family of subsets. The result is an order isomorphism, the
representation convention recorded in DOMAIN_AUDIT.md. The atom carrier has
an explicit exhaustive finite list. The empty join is zero, and the argument
also covers the one-element algebra, represented by the powerset of no atoms.

The general infinite Boolean representation remains unproved. The failure of
full-powerset representation in the infinite case is established below.

## Infinite Boolean algebra that is not a powerset

The carrier consists of predicates on Nat whose members or nonmembers have
a finite covering list. Closure under union, intersection and complement
is proved directly, and these operations form a complemented distributive
lattice. Singleton subsets give an injective infinite sequence, so this
Boolean algebra is infinite under the established finite-list convention.

Consider all singleton subsets at even indices. An upper bound contains all
even numbers, so it cannot be finite and must be cofinite. Infinitely many
odd numbers ensure that some odd point belongs to that bound. Removing it
leaves a finite-or-cofinite upper bound that is strictly smaller. Thus this
family has no supremum; merely observing that its union is absent would not
suffice, and is not the argument used.

Completeness is pulled back along any order isomorphism, using arbitrary
suprema and the earlier infimum construction. Since every full powerset is
complete, the counterexample is not order-isomorphic to the powerset of any
set, including sets in other universes. The general Boolean representation
as a subfamily closed under finite operations is not contradicted.

## Constructed real order

`RealOrder.lean` imports `Landau.FoundationsOfAnalysis.ChapterIV.Dedekind`.
`KaplanskyReal` is exactly that construction's `RealNumber`, whose positive
and negative values carry Chapter III Dedekind cuts; zero is a separate
constructor. `realPartialOrder.le` is definition 48, the union of strict
less-than and equality. Reflexivity, antisymmetry and transitivity are proved
from those definitions and the established real-order theorems. Trichotomy
(theorem 167) supplies totality. The constructed `real_upper_exists` theorem
provides a strictly larger real for every proposed upper bound.

These are concrete real-number examples, not results conditional on an assumed
linear order. Arbitrary real subsets inherit the order, so the subset result
also covers rational and integral subsets without requiring nonemptiness.
The rational embedding and rational-interval example are developed below;
no separate integer-carrier embedding is claimed here.
The transitive axiom audit includes the imported construction; no new axioms
or mathlib dependency are introduced.

## Extended-real completeness

`ExtendedReals.lean` adjoins two new constructors to the constructed real
carrier. Its finite comparisons are exactly `realPartialOrder.le`; negative
infinity is least and positive infinity is greatest. The order axioms,
totality and endpoint properties are proved explicitly.

For a nonempty bounded real subset S, the predicate A consists of real x
strictly below some member of S. A and its complement form a Dedekind
partition. Theorem 205 gives its boundary; order density shows every member
of S lies below that boundary, and every upper bound lies above it. This
proves a real supremum without assuming conditional completeness.

For an extended-real subset containing positive infinity, its supremum is
positive infinity. Otherwise examine its finite members: no finite members
gives negative infinity; an unbounded collection gives positive infinity;
a nonempty bounded collection uses the real supremum. Exercise 10 then
supplies all infima and the lattice property. In particular, the empty set
has supremum negative infinity and infimum positive infinity. No
nonemptiness or boundedness assumption restricts the completeness theorem.

## Bounded rational-interval counterexample

`RationalInterval.lean` uses the Chapter II positive rational equivalence
classes, embeds each as its rational cut in the positive real constructor,
and proves that non-strict order is preserved and reflected. The interval
carrier is a real subtype containing zero and exactly those positive rational
images at most two. Thus the positive-only convention of Landau Chapter II
does not accidentally remove Kaplansky's zero endpoint.

The source subset contains zero and the positive members q with q*q < 2,
using the constructed rational multiplication. The square-root-of-two cut
has exactly those positive lower members. Its irrationality is proved for
this particular cut, using the square identity, preservation of rational-cut
multiplication, and the proved natural-number parity descent.

An interval upper bound q is exactly an upper rational number of that cut.
If it were a least interval upper bound, it would also be least among all
upper rational numbers: those above two cannot be smaller than q. The cut
would therefore equal the rational cut at q, contradicting irrationality.
Zero cannot be an upper bound because the cut has a positive lower member.
The final theorem includes the chain property, both endpoints, failure of
a supremum for the precise source subset, and failure of completeness.

## Proper filters and the general Boolean representation

`BooleanFilters.lean` defines proper lattice filters as nonempty predicates
closed upward and under binary meets, excluding zero. Maximality is an
explicit predicate on such filters, not an existence axiom. Adjoining a
single element uses all elements above a meet of it with an old member;
the extension is proved proper when no such meet equals zero. Maximality
then forces a complementary element whenever the original is absent.
Together with distributivity, this proves the binary-join membership law.

The representation carrier is the type of maximal proper filters. The map
sends a to the filters containing a. Zero maps to the empty set, one to
the whole carrier, meets to intersections, joins to unions, and complements
to set complements. These laws are unconditional given the Boolean-algebra
structure, but they alone do not prove an embedding: no existence or
sufficiency of maximal filters has yet been established.

Two prerequisites for that missing step are proved: unions of nonempty
inclusion chains remain proper filters, and a failed comparison a <= b
produces the proper principal filter generated by a meet a complement of b.
Every proper extension of this filter contains a and excludes b. The chain
union lemma explicitly requires a nonempty chain; an eventual maximality
argument must use the initial filter as the bound for the empty chain.
The full source theorem remains inventoried until maximal extensions exist
and the resulting map is proved injective. No Zorn or compactness axiom has
been introduced.
