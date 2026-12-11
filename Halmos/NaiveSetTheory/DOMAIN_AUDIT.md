# Domain audit: sections 6-25

These are reviewed statement specifications and counterexamples, not completed
Lean proofs. Authoritative source: SRC-000486; all pages below were checked
against PDF images. The corresponding records live in coverage/issues.json.

## Product relations (printed 27, PDF 35, lines 38-40)

The source gives the domain and range of X times Y as X and Y without an
empty-factor qualification. The corrected statements retain all sets:

| Quantity | If the other factor is nonempty | If the other factor is empty |
|---|---|---|
| Domain of X times Y | X | Empty |
| Range of X times Y | Y | Empty |

For X = {empty} and Y = empty, the relation is empty, so its domain is empty,
not X. Swap the factors for the range counterexample. Both original equalities
hold together precisely when both factors are nonempty or both are empty.

This does not affect equality on X: its domain and range are both X even
when X is empty. Bounded membership between X and PowerSet(X) also has the
stated domain X and range PowerSet(X) minus {empty}, including empty X.

## Coordinate maps (printed 32, PDF 40, lines 13-19 and 34)

Coordinate maps exist for all factors. Their exact properties are:

| Map | Onto its designated factor exactly when | One-to-one exactly when |
|---|---|---|
| First coordinate, X times Y to X | X is empty or Y is nonempty | X is empty or Y has at most one member |
| Second coordinate, X times Y to Y | Y is empty or X is nonempty | Y is empty or X has at most one member |

Again X = {empty}, Y = empty refutes the source's unqualified assertion that
the first coordinate map is onto. The empty-domain map is still one-to-one.
Both projection sets and projection maps are separately inventoried: a map's
range is the corresponding projection set of its product domain.

## The full equivalence relation (printed 28, PDF 36, lines 17-18)

For every x in X its class under X times X is X. It follows that its quotient
is {X} when X is nonempty, and empty when X is empty. The source's description
of X as the only class needs the nonemptiness condition. An empty class is
never a block of a partition. The partition/quotient correspondence and the
canonical onto map X to X/R remain valid on the empty carrier.

## Function graphs (printed 30-33, PDF 38-41)

Use the global uniqueness condition at PDF 38 line 9 together with the
function-set bound at line 20 to read the opening function definition:
a globally single-valued relation with domain X and range included in Y.
Requiring only a unique value *among* members of Y, while permitting extra
pairs outside Y, is not the intended definition.

The graph is the function; its codomain is an external bound. A graph may
therefore be a function into several different codomains. Function evaluation
and direct image are distinct operations despite the source using f(A) for
both. Evaluation requires a member of the domain; image requires a subset.

The kernel/fiber paragraph assumes f is onto. Its statements retain that
scope. Distinct fibers then correspond bijectively to kernel classes, including
the empty-to-empty case. No arbitrary nonempty fiber is supplied by choice.

## Forward reference (printed 23, PDF 31, lines 14-17)

The source poses this before defining order and calls its formulation
unofficial. The audited interpretation uses total orders, as in its finite
ordered-list example, and the principal weak initial segments of section 14.
For a family F of subsets of A, an intrinsic criterion is:

- F is linearly ordered by inclusion and its union is A.
- For every a in A there is a least member P(a) of F containing a.
- The assignment a -> P(a) is a bijection from A onto F.

Recover a<=b exactly when P(a) is included in P(b), equivalently a belongs
to P(b). These conditions are also necessary for principal weak segments of
a total order. Empty A corresponds to empty F. An arbitrary inclusion chain
need not satisfy the criterion. This settles statement scope and dependencies;
it does not constitute a Lean proof.

## Partial products (printed 36, PDF 44, line 40)

For J included in I, restriction from the I-product to the J-product is onto
exactly when the J-product is empty or the product over I minus J is nonempty.
A complementary tuple extends every J-tuple by gluing. Conversely, if the
J-product is nonempty and restriction is onto, an extension supplies a
complementary tuple. No choice over a family of witnesses is required.

Take I a singleton with an empty factor and J empty. The full product is empty,
whereas the J-product contains the empty function, so restriction is not onto.
A fixed full tuple suffices for surjectivity; merely nonempty factors do not
justify it before the choice axiom.

## Family intersections and extremal properties (printed 35-39, PDF 43-47)

Unrestricted family intersection requires a nonempty index set. Nested
intersection identities retain nonempty outer and inner families; mixed
intersection identities retain nonempty indices for both families. Bounded
preimage/intersection identities can include empty families when their ambient
domain and codomain are explicit.

The union's least-upper-bound characterization includes both being an upper
bound and inclusion in every upper bound. Minimality alone does not characterize
the union. The intersection characterization has the dual two requirements.

## Natural numbers and recursion (printed 44-49, PDF 52-57)

Omega is constructed by intersecting the successor subsets of one infinity
witness, not a purported set of all successor sets. Minimality proves independence
of the witness. Peano properties I-V are derived from this construction. Natural
transitivity and lack of self-membership are proved by induction; they do not
license unrestricted Foundation or a claim that arbitrary sets lack cycles.

The recursion proof's least closed relation needs a value at every natural
number as well as at most one value there. Totality follows by induction from
the initial pair and closure. The inventory records it separately from the
source's deletion argument for single-valuedness. Existence and uniqueness of
the recursively defined function remain distinct proof obligations.

## Finite cardinality (printed 50-53, PDF 58-61)

Finite means bijective with some natural number. Cardinality here is defined
only for finite sets, with uniqueness of the natural representative proved
first. This suffices for the earlier power-set exercises; transfinite cardinal
arithmetic is not a prerequisite.

For finite E and F, E^F is the set of functions from F to E, and its cardinality
is (#E)^(#F). The recursive power convention gives m^0=1, including 0^0=1.
This agrees with the unique empty function. A nonempty domain has no function
into empty. Strict multiplication monotonicity retains its nonzero factor
hypothesis. The source's unenumerated power-law exercise remains an open scope
item rather than a fabricated numbered list.

## Relation equations and order bounds (printed 54-57, PDF 62-65)

For an arbitrary relation R in X, antisymmetry says that R intersect its
converse is included in the identity, equivalently that the difference from
the identity is empty. Equality with the identity additionally asserts
reflexivity. Total comparability says R union its converse equals X times X;
being a total order also requires the partial-order conditions.

Removing and adjoining the diagonal are not inverse operations on arbitrary
relations. Their round trips require reflexivity or irreflexivity respectively.
The literal source convention for a relation that partially orders X is retained
separately from the usual strict-part definition.

Lower and upper bounds always belong to the ambient poset. Infimum is a
greatest lower bound and supremum a least upper bound; neither need belong to
the bounded subset. The image resolves a subscript/superscript confusion in
the infimum text and preserves the bar on weak initial segments.

## Choice formulations and infinite sets (printed 59-61, PDF 67-69)

The source Choice axiom specifies a nonempty family of nonempty sets. Empty
indexed products contain exactly the empty function, independently of Choice.
Finite choice is recorded without a dependency on Choice.

The selector, relation-uniformization, and disjoint-transversal equivalences
are obligations over the source theory excluding Choice. Reverse directions
must derive Choice from the alternative principle, not assume it. The same
base-theory restriction applies to the later Zorn equivalences.

The selected sequence v from Omega to an infinite X is injective and hence
bijective onto its range. It is not asserted to be onto X. Shifting along this
sequence produces an injection h from X to itself with range exactly
X minus {v(0)}. The proper-self-equivalence characterization of infinity uses
Choice in the direction starting from an arbitrary infinite set.

## Zorn's lemma and towers (printed 62-65, PDF 70-73)

Every chain includes the empty chain in Zorn's hypothesis. An upper bound of
the empty chain belongs to X, so the hypothesis entails that X is nonempty.
The least-upper-bound variant also includes the empty chain; its supremum is
a least element. Omitting it would admit the empty poset as a counterexample.

The source's passage from principal segments to all chains needs explicit
maximal-chain reasoning. In the poset with incomparable a,b below t, the chain
{a,t} is maximal, but is not a principal weak segment: the segment at t is
{a,b,t}. A maximal chain C nevertheless yields a maximal element: take an
upper bound u; adjoining u preserves the chain, so u belongs to C. Any element
strictly above u could also be adjoined, contradicting maximality.

The tower proof uses a bounded, nonempty family of towers inside PowerSet(K).
The ambient family K is itself a tower. Its least tower T0 is therefore a
legitimate nonempty intersection. The image distinguishes the adjunction set
hat(A) from A and confirms membership in T0 in the comparable-member argument.

The extension map g preserves comparability; the word onto on printed page 65
cannot mean surjective here. For X={x} and K=PowerSet(X), both empty and {x}
belong to T0 and are comparable, while g sends both to {x}. Empty has no
preimage. Only preservation is required to show the comparable members form
a tower, which makes T0 a chain and its union a fixed point of g.

## Continuation and well ordering (printed 66-69, PDF 74-77)

Continuation makes the smaller well order a strict principal initial segment
of the larger. Use equality or continuation for the reflexive partial order
required by Zorn. Partial well orders on subsets of X can be encoded as order
relations inside PowerSet(X times X); recovering the carrier from the domain
connects this encoding to the earlier structured-pair definition.

A union of a continuation chain inherits every member order. That agreement is
required even if one member already has the whole union carrier: the condition
about continuation of smaller members alone would then fail to determine a
unique order. In proving well ordering, the least point of E intersect a chain
member is least in E, not necessarily in the full union U as the text says.

Ordinary order-preserving inclusion is insufficient. Increasing finite natural
initial segments, each ordered by reverse magnitude, are well ordered, but
their union is reverse Omega, which has no least element. The continuation
condition excludes these inclusions.

The local criterion using well-ordered strict initial segments requires a total
order. A two-element antichain has empty, well-ordered strict segments, but is
not well ordered. A well ordering supplied by the well-ordering theorem also
need not extend a given partial order; the order-extension exercise is a
separate assertion.

## Transfinite recursion (printed 70-71, PDF 78-79)

Sequences of type a are functions on the strict segment s(a) of the specified
well order W. The sequence-function domain is bounded by PowerSet(W times X).
This avoids an unrestricted collection of functions or an implicit use of the
later substitution axiom. Empty W gives the empty solution. If W is nonempty,
existence of a sequence function into X already forces X to be nonempty,
because the empty predecessor sequence at the least element is in its domain.

The source's induction shifts from at most one value to a unique value without
justifying existence. The registered repair proves exactly one value at each
stage. Unique predecessor values form a graph t by specification; f-closedness
supplies (a,f(t)). Removing any extra pair preserves closedness: at index a,
all predecessor sequences in the remaining relation agree with t by the
induction hypothesis; at other indices the removed pair is irrelevant. This
proves totality and single-valuedness together, with no arbitrary selections
and no circular use of the theorem's global uniqueness assertion.

## Similarity and comparison (printed 71-73, PDF 79-81)

Similarity requires a bijection with a<=b iff f(a)<=f(b). The strict-order
exercise also requires both directions. The identity from a two-point antichain
to a two-point chain is a monotone bijection, but not a similarity. Similarity
and equinumerosity remain distinct predicates despite their flattened text-layer
symbols. A similarity into a subset means an isomorphism onto its range; it
need not be onto the entire ambient set.

The comparison construction uses nonempty X,Y and assumes neither is similar
to a principal initial segment of the other. Its sequence rule uses the least
strict upper bound when possible and otherwise the least point of Y. During
the constructed recursion, failure to find a strict upper bound would identify
Y with a strict segment of X. At the end, a proper downward-closed range would
identify X with a strict segment of Y. These contradictions supply the omitted
existence and surjectivity steps. Empty carriers are handled before this
construction. The alternative proof by matching initial segments is recorded
separately and does not depend on transfinite recursion.

## Substitution and ordinal construction (printed 74-77, PDF 82-85)

Substitution is a scheme over encoded sentences with explicit parameters and
free-variable conditions. Given a set A and an existing set fiber for every
a in A, it supplies a function assigning the entire fiber to a. It does not
permit unrestricted comprehension over arbitrary Lean predicates.

The motivating relation of pairs (n,x) with x in F(n) is different from the
graph assigning n to the set F(n). Later F is reused for the individual ordinal
obtained after n successors of Omega. The inventory keeps these objects
separate. Finite successor functions exist by finite induction without a
common codomain for all lengths; collecting all lengths is the substitution
application. The source's assertion that earlier axioms cannot prove this
collection remains an explicit metatheoretic obligation requiring a precise
earlier theory and conditional model or relative-consistency formulation.

The ordinal definition initially includes a well order. Uniqueness of the order
then identifies strict order with membership and weak order with membership
or equality. This requires a bridge in the chosen pure-set representation;
it does not justify silently importing a typed ordinal model or Foundation.

The image-checked preview distinguishes omega*2 from omega^2 and multiplication
from exponentiation beyond epsilon_0. Epsilon_0 names the supremum of finite
omega-exponent towers. Its construction and the other preview identifications
now have exact dependencies on the reviewed ordinal-arithmetic definitions.
Use t(0)=1 and t(n+1)=omega^t(n), then epsilon_0=sup(range(t)); collecting
this sequence and proving the identifications remain proof obligations.

## Ordinal sets and counting (printed 78-80, PDF 86-88)

For distinct ordinals, membership, inclusion, and continuation are equivalent.
Without the distinctness hypothesis, membership corresponds to proper
inclusion. The source calls only transfinite ordinals without an immediate
predecessor limit numbers, so zero is not a limit in this formalization.

Union(C) is an ordinal and the least ordinal upper bound of any set C of
ordinals, including empty C with supremum zero. State this using quantification
over ordinal bounds, not a supposed poset whose carrier is all ordinals. The
successor of a hypothetical universal ordinal supremum proves that there is
no set of all ordinals; the Burali-Forti name refers to this argument.

In counting, the sentence asserting that alpha represents a predecessor
segment has a singleton fiber. The set-valued substitution axiom first collects
those singletons; taking the union of the function's range gives the set of
representatives. The representative assignment is an order similarity onto
its range, and that range is a transitive set of ordinals, hence an ordinal.
This supplies the compressed predecessor step for transfinite induction and
then the whole well order. Empty segments and empty carriers are retained.
Uniqueness is uniqueness up to order similarity followed by equality of similar
ordinals, not uniqueness of an ordinal merely equinumerous with the carrier.

## Ordinal arithmetic (printed 81-85, PDF 89-93)

Tag each summand with its index to obtain disjoint representatives. Indexed
ordinal sums require a well ordered index set, not summands increasing in
ordinal magnitude. Empty index sets and empty summands are allowed. A tagged
copy of each ordinal supplies canonical representatives; independence from
other well ordered representatives follows from their unique similarities.

Ordinal A times B uses reverse lexicographic order: compare the B-coordinate
first, then the A-coordinate. Thus alpha*beta consists of beta-many copies
of alpha. This orientation explains 2*omega=omega while omega*2>omega and
preserves the left distributive law without asserting the false right one.

The source's power sketch needs a zero-base clause. If its limit formula
literally takes sup {0^gamma : gamma<omega}, then 0^0=1 forces a result of 1,
contradicting the displayed law for positive powers of zero. Use 0^0=1 and
0^beta=0 for beta>0; for nonzero alpha and limit lambda use the supremum of
all alpha^gamma with gamma<lambda. The successor formula works for every base.

The earlier transfinite recursion theorem requires a fixed set codomain. It
cannot simply be instantiated with all ordinals. Establish coherent histories
on fixed exponent domains by transfinite induction: append a product at
successor stages; at limit stages use substitution to collect the unique
earlier histories and take their union, then form the required set of values
and its ordinal supremum. Compatibility and uniqueness remain proof obligations.

Ordinal exponentiation is distinct from the function-set construction. In
particular the ordinal 2^omega equals omega, whereas the set of all functions
from omega to 2 is a different object. The example (2*2)^omega=omega but
2^omega*2^omega=omega^2 also prevents importing the usual commutative
power-of-product law into ordinal arithmetic.

## Domination and Schroder-Bernstein (printed 86-89, PDF 94-97)

The introductory comparison of A and A+ concerns arbitrary sets. Since the
source axioms here do not include Foundation, retain the possibility A in A;
then A+=A. A new element is adjoined only when A is outside A. The comparison
of self-injections with finite subsets is separately registered for later
finite and infinite cardinal-arithmetic analysis.

Domination is a preorder on sets, not a partial order under literal equality.
Mutual domination implies equinumerosity. Its total comparability proof uses
the well-ordering theorem, whereas Schroder-Bernstein does not require Choice.

The alternating parent map in the ancestry proof is injective on the disjoint
union. Finite iterates may cycle; descendants are not assumed distinct. The
class without a parentless ancestor includes cyclic components. The three
classes on each side may be empty, so they are registered as disjoint covering
triples; omit empty blocks when invoking the earlier definition of partition.

The alternative exercise assumes arbitrary f:X to Y and g:Y to X. The map
T(A)=X minus g(Y minus f(A)) is monotone on PowerSet(X). Intersect all P with
T(P) included in P; this is a nonempty collection since it contains X. Its
intersection is a fixed point, giving the two required equations with B=f(A).
Injectivity is needed only to combine f and the inverse of g into a bijection.

## Countability, empty sets, and choice (printed 90-93, PDF 98-101)

Countable and denumerable both include finite sets here; countably infinite
means equinumerous with Omega. Surjections from a fixed countably infinite set
characterize only nonempty countable targets. The source subsequently omits
that qualification when enumerating summands. Handle empty summands separately
for binary unions. For an indexed countable union, selecting injections Xn to
Omega avoids trying to map an infinite block onto an empty Xn.

Given those injections, send each element of the union to the pair consisting
of its least containing index and its injection value there. A diagonal pairing
then gives an injection into Omega. Choice is retained to select the family
of injections. Individual countability assertions alone do not supply that
family. In contrast, an onto map from Omega has a canonical section using the
least preimage; no Choice is needed. Binary and finite unions, two-factor
products, and finite-subset encodings also admit constructions from finitely
many fixed injections.

The displayed diagonal array has entry T(i+j)+i in row i and column j, where
T(0)=0 and T(n+1)=T(n)+n+1. The image starts with rows 0,1,3,6 and 2,4,7,11.
The alternative dyadic partition includes zero only in its first block.

The exercise detecting well ordering from countable subsets assumes a total
order. A descending sequence from a nonempty subset without a least point
uses the available choice function and recursion. Cantor's diagonal argument,
on the other hand, proves non-surjectivity without either Choice or an
injectivity assumption on the candidate map. It applies to function-set
2^Omega, which is uncountable; ordinal 2^Omega remains Omega.

## Cardinal arithmetic and construction (printed 94-102)

The final exercises on printed 98 need corrections: `a+b=ab` requires both
cardinals nonzero when at least one is infinite; `a^b=a` for infinite `a` and
finite `b` requires `b>0`. The second operation is exponentiation, confirmed
from the image. Zero factors and zero exponents are not silently excluded.

Cardinality is constructed from the least ordinal representative. Existence
uses WellOrdering and Counting, and Cantor bounds all equinumerous ordinals
inside an ordinal representing the power set. These proofs use set domination,
not the cardinal arithmetic that section 24 temporarily borrows from section
25. The claim that all equinumerous copies cannot form a set requires a
nonempty original set: the empty set has the equivalence class `{empty}`.

Indexed sums and products use set-indexed families. Substitution collects
canonical initial-ordinal representatives; Choice selects component bijections
when comparing arbitrary families. Empty sums are zero and empty products one.
Konig's inequality includes the empty index set. The three exponent identities
retain every zero case; the first formula on printed 96 is absent in extraction
but visible in the image.

For the squaring proof, a maximal partial bijection must have infinite domain.
A finite partial bijection extends over a countably infinite enlargement because
the remaining domain and range are both countably infinite. This supplies the
hypothesis needed for absorption of the three new Cartesian-product blocks.
Alternatively one could apply Zorn only to extensions of a fixed countably
infinite partial bijection. Neither argument is claimed implemented.

Permutation counts are `n!` for finite size `n`, including `0!=1`, and `2^a`
for infinite size `a`. The countably infinite subsets have cardinal zero for
finite carriers and `a^aleph_0` for infinite carriers. The latter lower bound
uses graphs of functions into `A`, transported from `A times omega` into `A`;
its upper bound selects enumerations using Choice.

The earlier self-injection/finite-subset comparison now has explicit answers:
equality for size zero; fewer self-injections for sizes 1, 2, 3; more for every
finite size at least 4; and infinite sizes `2^a` versus `a`. These are statement
specifications and proof plans, not completed proofs.

Cardinal and ordinal operations retain distinct names. The supremum of a set
of cardinals needs a proof of initiality as well as an ordinal supremum proof.
Aleph enumeration uses coherent histories on each fixed ordinal domain; it
must not invoke a recursion theorem with a set of all cardinals as codomain.

CH and GCH are definitions of conjecture propositions. The source's historical
CH consistency assertion is a separate metatheorem with unresolved relative-
consistency scope. Neither conjecture is installed as an axiom or theorem.
The index contributes navigation only; its union-axiom page reference is 4,
while the authoritative body statement occurs on printed 12.
