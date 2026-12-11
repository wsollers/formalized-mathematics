# Representation and proof choices

## Chapter I

`ChapterI.Natural` consists of a Lean natural value together with a proof that
it is strictly positive. Thus there is no inhabitant with value zero. Equality
is identity, and `natural_ext`/`natural_eq_iff` establish that equality is
determined by the value. Every positive Lean natural is represented by the
constructor. This is a concrete model of Landau's positive natural numbers;
no theorem quantifies over all of Lean's naturals in place of Landau's domain.

Axiom 1 is represented by a typed term for one. Axiom 2 is realized by the total
successor function and a proof of single-valuedness. Axioms 3 and 4 are proved
properties of that function. Axiom 5 is derived from Lean's natural induction,
starting at one. Predicates `Natural → Prop` represent arbitrary sets; no
decidability assumption is imposed on them. These are model realizations, not
new logical axioms and not a claim of an internal consistency proof for Lean.

Addition and multiplication are restricted from Lean's operations, with proofs
of closure in the positive domain. Theorems 4 and 28 separately prove existence
and uniqueness among **all binary operations** satisfying the source recursion
equations. Definition 1/6 may precede its joint theorem in Lean to provide the
candidate operation, but uniqueness is not assumed. The aliases point directly
to the original numbered declarations.

Definitions 2 and 3 use existence of a positive additive difference, exactly as
in the book. Definitions 4 and 5 use a disjunction with equality. The lemmas
`lt_iff_val` and `le_iff_val` justify transport to the native order. Lean's `≥`
notation reverses `≤`; `ge_iff_definition_4` records agreement with Landau's
separately stated greater-or-equal definition.

Theorems 9 and 10 include pairwise exclusion of the three alternatives, as well
as exhaustiveness. Theorem 9 also includes uniqueness of the positive
differences. Theorems 19, 20, 32 and 33 are conjunctions of three separate
implications, preserving the source's word “respectively.” Mixed-order theorems
include both cases. Theorem 27 includes membership of the least element and
strict comparison with every different member of the arbitrary nonempty set.

Arithmetic proofs use core `Nat` lemmas and Lean's `omega` proof-producing
tactic. There is no mathlib dependency. Some proofs use standard Lean logical
axioms `propext`, `Quot.sound` (including function extensionality), and
`Classical.choice` (including classical logical reasoning over arbitrary sets
and some tactic-generated proofs). The per-declaration transitive axiom lists
are recorded in `coverage/verification.json`; no additional axiom is accepted
by the checker. This is distinct from the five *mathematical* Peano axioms,
which have all been realized and checked.

`coverage/supporting.json` lists explicitly authored helpers and notation
instances separately from source statements. Compiler-generated constructors,
recursors, and derived instance internals are audited transitively when used.

## Unnumbered material

Chapter I's unnumbered mathematical definitions and standalone supporting claims
are in `ChapterI/Unnumbered.lean`, including equality laws, least-element
terminology, the two preliminary remarks on reversed order and distributivity,
and the consequences of chained equalities/inequalities.

The remaining convention records describe book typography: chained equality,
parenthesized arguments, and chained inequalities. Lean expresses their
mathematical content with separate hypotheses and explicit parentheses. These
records have not been counted as proved theorems or implemented definitions.
The completed page audit keeps these records documented separately; it does
not assign them unrelated or vacuous declarations.

## Chapter II: fractions and ordering

Definition 7 is the ordered product `Natural × Natural`; both entries are
positive. Definition 8 compares cross products. It is deliberately separate
from pair equality: equivalent fractions can have different entries. Theorems
37–39 prove reflexivity, symmetry and transitivity before equivalence classes
are introduced as predicates containing precisely the equivalent fractions.
The unnumbered class-characterization theorem proves that equivalent fractions
have identical classes, and conversely.

Definitions 9–12 and Theorems 41–55 use cross-product order. The local symbols
`<ₑ`, `>ₑ`, `≤ₑ`, `≥ₑ` avoid the lexicographic order on pairs. The non-strict
symbols use equivalence, not identity. Theorems 44–47 and the two preliminary
remarks establish independence of representatives. Theorem 55 constructs the
mediant `(x₁ + y₁, x₂ + y₂)`, with both entries positive, and proves both strict
inequalities. This part uses the preceding natural-number results and core
arithmetic; it does not identify fractions with Lean rationals.

## Later constructions

Fractions must remain ordered pairs of positive natural numbers until their
equivalence classes are introduced. Cuts must be over positive rationals.
Signed reals and complex pairs are subsequent constructions. The whole book
must not be collapsed into a single ambient field without constructing and
verifying the required identifications. These successive constructions and
identifications are implemented and verified.

## Fraction addition and subtraction

Definition 13 adds positive-natural pairs. Theorems 56-67 retain fraction
equivalence in their conclusions. Definition 14 is defined only with a proof
that the first fraction is larger; its numerator is the positive difference
of cross products and its denominator is the product of denominators.
The helper `subtraction_numerator` proves that this is exactly Landau’s
chosen positive-natural solution. Theorem 67 proves existence and uniqueness
up to equivalence, without asserting false uniqueness of ordered pairs.
Definition 14 precedes Theorem 67 in Lean to let the theorem verify that
specific construction; original source numbering and locations are retained.

## Positive rational classes

Definition 16 is a subtype of fraction membership predicates: its elements
are exactly the equivalence classes defined in section 1. Definition 17 uses
Lean equality, with a proof that this is equivalent to having the same members.
Definitions 18-19 quantify over member fractions; transport lemmas prove
independence of representatives. Addition and multiplication form the class
of results from any members, using the already verified congruence laws.
Definition 23 uses classical choice only to name the unique class whose
existence Theorem 101 proves; its domain requires a strictly positive difference.
The compiler records this use of the standard Classical.choice principle.
These rational numbers contain neither zero nor negative numbers.

## Positive integers within the rationals

Definition 25 selects rational classes containing a denominator-one fraction.
`Integer` is the corresponding subtype, still positive. The natural-to-integer
map and its inverse are proved inverse and injective; Theorem 113 proves all
five Peano properties on this actual subtype. Definition 26 explicitly embeds
the former natural numbers into rational classes, avoiding an implicit change
of domains. Definition 27 names the unique quotient class proved by Theorem
110. The quotient agrees with the original fraction class for integer operands.
Theorem 115 retains the integer quantifier in its Archimedean bound.

## Cuts of positive rationals

Definition 28 retains Landau’s original nonempty/proper, separation, and
no-greatest-member conditions on predicates over the positive rational classes.
The parenthetical greatest-member definition is recorded separately. The
unnumbered CutCharacterization theorem proves equivalence with downward closure
and existence of a larger member. Definition 29 uses subtype equality with an
explicit extensionality theorem. Definitions 30-31 use Landau’s existential
lower/upper witnesses rather than importing a real-number order.

Cut addition retains the exact set of sums of lower numbers. Theorem 129
proves both cut validity and exclusion of upper-number sums. Theorem 132
uses induction and the rational Archimedean property to prove an exact gap;
this replaces Landau’s least-crossing-index argument without changing its
statement. Its subtraction expression explicitly carries the required proof
that the upper rational exceeds the lower rational.

Cut subtraction uses the set of D for which some upper number Y of the
subtrahend has Y + D lower for the minuend. `differenceLowerClass_iff` proves
this is exactly Landau’s set of positive differences X - Y. Theorem 140
constructs this cut and proves both the addition equation and uniqueness.
Definition 35 keeps the explicit construction and requires strict cut order.

Cut multiplication retains the set of products of rational lower numbers.
Theorem 141 proves cut validity and exclusion of upper-number products.
Distributivity handles distinct lower factors by comparison and downward
closure. Strict multiplicative monotonicity follows from the proved cut
subtraction theorem, distributivity, and strict growth under addition.

## Rational cuts and reciprocals

Definition 37 constructs R* from the positive rationals strictly below R.
The reciprocal lower class uses an upper U with U times D strictly below one.
The equivalence proof identifies it with Landau’s reciprocals of upper numbers
excepting a possible least upper number; the endpoint exclusion is explicit
in the separately tracked source construction theorem. Theorem 152 proves
that the product is exactly 1*. Theorem 153 establishes unique division, and
Definition 38 names this unique cut using the standard choice principle.

## Rational and integral identification inside cuts

Theorem 154 proves both directions of all three comparisons under R to R*.
Theorem 155 contains all four arithmetic correspondences, with the positive
domain proof for subtraction. IntegralCut is the actual subtype of integral
cuts, and Theorem 156 proves all five Peano properties for it. Definition 41
keeps the source’s identification explicit as a map; internal rational classes
and cuts are not silently conflated.

Theorem 157 includes both existence of a least upper rational and the
identification with its rational cut. Theorem 158 distinguishes membership
of old rational numbers from comparison of their images as cuts. Theorem
160 uses division and rational-cut density to find strict upper rational
factors, which imply the source’s required non-strict comparisons. This
replaces the source’s product-error estimate without changing its statement.

## Square roots and irrationality

Theorem 161 constructs a cut whose lower rationals have squares in the given
cut. A positive increment estimate proves the absence of a greatest lower
rational. The product equality uses rational upper factors from Theorem 160;
strict product monotonicity proves uniqueness. The source construction assertion
is separately tracked at printed p. 65 (PDF 79, line 64).

Definition 42 is precisely the negation of rationality from Definition 39.
Theorem 162 uses the constructed square root of the positive integer two. A
rational representation would yield x squared equal to twice y squared, with
y positive. Parity and strong induction produce an impossible smaller positive
denominator. This replaces Landau’s subtraction descent without changing the
statement or using ambient real numbers, rational square-root axioms, or a
pre-existing irrationality theorem.

## Signed real numbers

Definition 43 is an inductive type with positive, zero, and negative constructors.
The positive and negative constructors carry Chapter III cuts, so their
injectivity and disjointness are intrinsic to the construction. The sign
predicates inspect constructors independently of order. Definition 45 retains
cut order for positives, reverses it for negatives, and places zero between
the signs. Definition 44 returns a real number, including zero, rather than a
necessarily positive cut.

Definitions 49-51 are total predicates extending the earlier positive
classifications. Zero is rational and integral, and is not irrational; negative
classification is determined by the underlying positive cut. The unnumbered
rational-translate argument uses positive rational subtraction and cut-addition
cancellation. It does not assume later signed-real addition.

## Signed addition and subtraction

Definition 52 uses positive cut subtraction when signs differ, retaining zero
when magnitudes agree. Definition 53 exchanges the positive and negative copies
and fixes zero; Definition 54 adds this negative. Cut subtraction remains
restricted to strictly ordered positive magnitudes.

Theorem 184 constructs positive-difference representations using a positive
offset of one. For Theorem 185, a balance predicate records an equation solely
between positive cuts. Its characterization and compatibility with real addition
are proved in all sign cases. Theorem 186 then follows from associativity of cut
addition, as in the source. Theorem 187 identifies the unique solution explicitly
as the defined difference; Theorems 188-191 establish additive order laws.

## Signed multiplication and division

Definition 55 retains positive cut products and applies the source sign rules.
Theorem 200 handles a positive factor times a difference of positive numbers,
including negative and zero differences. Theorem 201 uses the arbitrary
positive-difference representations from Theorem 184; no ring structure or
distributivity axiom is imported.

Theorem 204 constructs inverses from signed copies of positive cut quotients.
Uniqueness follows from the proved zero-product law and distributivity.
Definition 56 takes a proof that the denominator is nonzero and selects this
unique solution. A separately tracked theorem establishes agreement with
Definition 38 on positive inputs.

## Dedekind completeness

A division of all signed reals is represented by a predicate A and its complement.
RealPartition requires both classes to be nonempty and every first-class member
to be strictly below every second-class member. It does not assume a boundary.
When A contains a positive real, the constructed cut is the union of the lower
rational classes of its positive members. A proved equivalence identifies this
with Landau’s first-class positive rationals excluding any greatest member.

The remaining existence cases use zero or reflect signs and interchange the
classes. Uniqueness follows from the proved density of the signed-real order.
Theorem 205 therefore establishes completeness without importing an ambient
real-number completeness axiom. The preliminary remark proves that the strict
and non-strict lower classes are distinct valid partitions and exhaust all
partitions with a given boundary.

## Complex pairs and addition

Definition 57 is the native product of two constructed signed reals. Product
equality is componentwise equality. Definitions 58 and 59 retain the source
constants n and e through numbered declarations and descriptive aliases.
Theorem 212 states both the coordinate-difference solution and its uniqueness;
Definition 61 uses that explicit pair. Definition 62 remains zero minus the
input, with componentwise negation proved in Theorem 214.

## Complex multiplication and division

Definition 63 is the explicit two-coordinate product from the source. The
zero-product proof uses real sum-of-squares nonvanishing and the previously
proved real arithmetic, without an imported complex-field structure.
Associativity and distributivity normalize expressions using proved real laws.
The temporary three-term real abbreviations in Theorem 226’s proof are actual
Lean definitions, with their association identities proved separately.

The inverse in Theorem 229 has coordinates H1 divided by D and the negative of
H2 divided by D, where D is the sum of their squares. Nonvanishing of D is proved
from the nonzero complex input; both inverse coordinates are checked by real
cancellation. Definition 64 requires a nonzero denominator and selects the
unique multiplication solution.

Theorems 230-256 derive the subtraction and quotient identities from the unique
addition and multiplication solutions. Quotients remain dependent on explicit
nonzero proofs; product and quotient nonvanishing are proved before they are
used as nested denominators. No totalized division-by-zero operation is added.

## Conjugation and absolute value

Definitions 65–68 and Theorems 257–273 use the constructed real-coordinate
pairs. Conjugation negates the second coordinate. Positive square roots are
the cuts constructed in Theorem 161; zero has square root zero. The supporting
`nonnegativeSquareRoot` function requires a proof of nonnegativity, so no
value is silently assigned to a negative radicand. The modulus is the square
root of the sum of coordinate squares. Multiplicativity, division, and both
triangle inequalities are proved from the preceding real and complex laws.
The two order assertions inside the proofs of Theorems 265 and 273 have
synthetic section/page/line/order identifiers; these are not Landau numbers.

## Finite positive sequences

An initial segment is the subtype of Landau positive naturals bounded by `x`.
`segmentOfFin` and `segmentToFin` are proved inverse: zero-based index `i`
represents positive index `i + 1`. Theorem 274 rules out a bijection between
unequal such segments. Theorems 275–278 use `Fin x.val` through this explicit
equivalence; no empty sequence is included because `x` remains positive.
`ArithmeticOperation` has exactly the two cases addition and multiplication.
The unique prefix-fold function starts at the first term, and Definition 69
selects its final value. These are actual functions and operations, including
the unnumbered conventions, rather than propositions about placeholder symbols.

For Theorem 283, `List.ofFn` enumerates exactly the finite sequence domain.
Injectivity gives a duplicate-free index list and surjectivity gives every
index; equality of occurrence counts proves that reindexing is a permutation.
Lean core supplies the generic permutation fold theorem. The independently
proved `finiteFold_eq_listFold` bridge identifies this fold with Definition 69;
the temporary fold identity element does not extend Landau's definition to
empty sequences. No new axioms or mathlib dependency are introduced.

## Signed interval endpoints

Definition 70 and Theorems 284–286 use native `Int` coordinates.
`integerIndexReal` sends zero to the constructed real zero, positive magnitudes
to their positive rational cuts, and negative magnitudes to the negative copies
of those cuts. Its range is proved to be exactly Definition 51; injectivity,
strict order, negation, and addition compatibility are also proved. Thus these
coordinates retain the signed integer domain and arithmetic, rather than
restricting the source to positive endpoints.

An interval is the actual subtype of coordinates between its two endpoints.
The source hypothesis that the lower endpoint is no greater than the upper
one is required by Definition 70. Its length is the positive natural
`(x + 1 - y).toNat`; explicit inverse conversions to `Fin` justify the shift
from source index `n` to `(n + y) - 1`. Restriction, translation, and bijective
reindexing retain the full finite domains. No empty-fold convention is added.

## Powers and final real incorporation

Definition 71 takes explicit evidence of its domain: the exponent is positive
or the base is nonzero. The internal natural recursion has an identity base
case for proving the laws, but the source power operation does not admit
zero to exponent zero or to a negative exponent. Its positive branch is proved
equal to Definition 69; its negative branch is the specified reciprocal.
Theorems 292, 294, and 297 retain their alternative hypotheses rather than
assuming every base nonzero.

Theorem 298 includes all six arithmetic/absolute-value correspondences.
Theorem 299 realizes the five Peano properties on the actual subtype of
positive integral complex pairs. Definition 72 keeps the real embedding
explicit and includes separate classification clauses for real, integral,
rational, irrational, positive, and negative complex numbers; these clauses
are listed in the coverage review as components of Definition 72. Order is
defined on the embedded-real subtype only. Theorem 301 includes both the
Cartesian formula and existence and uniqueness of its real-coordinate pair.
The unnumbered final division formula retains the requirement that the two
denominator coordinates are not both zero.

## Final proof-local constructions

The section 8 audit includes the explicit partial-fold extension and its
recursion proof, all four permutation maps in Theorem 283, both composition
identities, and restrictions at fixed endpoints. Transpositions are verified
for arbitrary bijections, without assuming the contradictory size hypothesis
of the pigeonhole reductio. Their source instances preserve Landau's indices
through the proved positive-index/Fin equivalence.

Induction sets are predicates with the source parameters fixed and all stated
sequence quantifiers retained. Defining these predicates does not assume their
universal truth; the numbered theorems prove the corresponding conclusions.
`RealComplexStructuralCorrespondence` explicitly proves the final bijection,
arithmetic preservation, and order correspondence on embedded real numbers.
