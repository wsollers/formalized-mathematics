# Domain audit: sections 6-13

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

The intrinsic characterization of order-prefix families is explicitly posed
before order is defined. The exercise is retained, with its formal scope and
later source dependencies still open. A family of principal inclusive initial
segments must not be replaced by an arbitrary inclusion chain. The finite
four-point example and ordered-pair construction have independent records.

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
