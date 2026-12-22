# Representation

Herbert B. Enderton, *Elements of Set Theory*, Academic Press. `Lean` is the metalanguage. Statements in a mathematical
model do not establish derivability in a source calculus or consistency of
an axiomatic theory. Book items use a source ID and a direct readable
abbreviation; supporting definitions are not additional coverage. The
[ledger](coverage/manifest.json) records dependencies and library references.

## Chapter01 · Introduction

Use `ZFSet` for sets as elements and the iterated singleton examples,
matching Halmos. `⊆` permits equality and is distinct from `∈`. A class
is represented in the metalanguage by a predicate on `ZFSet`, without
assuming that predicate is the extension of a set. The Russell argument
does not need regularity.

## Chapter02 · Axioms and operations

Existence assertions are proved in the model `ZFSet`; separation is
parametric in a property, not a derivability claim for a syntactic schema.
`⋂₀ A` is used as an intersection satisfying the membership law only
under `A.Nonempty`; Mathlib’s default at the empty family is not a
universal set. Set difference is relative to its first operand.

## Chapter03 · Relations and functions

Kuratowski pairs, products and the double union are untyped `ZFSet`
constructions. For graph laws use a binary predicate `R x y` on typed
carriers; even a non-relation set induces such a predicate by testing
membership of its ordered pairs. Converse discards non-pair elements; the
double-converse statement is therefore only about graphs. Total maps in
3J use subtypes as needed, retaining the nonempty source assumption.

## Chapter04 · Natural numbers

Use `insert x x` for the untyped successor. Rather than presuppose a least
inductive set, separate it from an inductive witness, then show its members
are exactly the values of `numeral`. Numerical equations use `ℕ`. The
categoricity argument is the independent typed recursion proof also used
in the second-order logic chapter; it uses injectivity, omission of zero
and induction on arbitrary subsets, not a first-order induction scheme.

## Chapter05 · Construction of the real numbers

Integer representatives are pairs of naturals; `difference` maps them to
`ℤ` and equality there is proved equivalent to the source relation. The
arithmetic laws after passage to a quotient are stated for standard types;
they do not stand in for well-definedness of operations on representatives.
Dedekind cuts are actual rational subsets, ordered by inclusion. The
supremum argument uses union, not completeness of a pre-existing `ℝ`.
The later ordered-field exercises use the standard structures separately.

## Chapter06 · Cardinal numbers and choice

Work with types in one universe (subsets use their subtypes). An equivalence
is a bijection, an embedding is an injection. Cardinal order on the quotient
and arithmetic on it use `Cardinal`. Choice statements below hold in Lean;
proving several of them using choice is **not** the equivalence over a
choice-free axiom system. CH is stated, never assumed.

## Chapter07 · Orderings and ordinals

A structure has a typed carrier and a binary relation; `RelIso` preserves
and reflects that relation. Induction takes the actual well-foundedness
hypothesis. Use `ZFSet.IsOrdinal` on pure sets and `Ordinal` for order
numbers. The `toZFSet` and `rank` bridge keeps membership distinct from
comparison of types. Since `ZFSet` is already well founded, this does not
show that regularity follows from the other axioms.

## Chapter08 · Ordinals and order types

Use `Ordinal` arithmetic, not commutative cardinal arithmetic. The order of
the factors and of the arguments of a normal function matters. `IsNormal`
means strictly increasing and continuous at limits. Arbitrary class
operations are represented by universe-preserving functions, so no
quantification over all definable classes in the object theory is claimed.

## Chapter09 · Special topics

Well-foundedness is tested on the whole typed carrier, with the book’s
predecessor orientation. Closure uses nonempty paths and does not add
reflexivity. For cardinal cofinality take the initial ordinal first. The
source admits zero and one as regular, so use the equality definition
rather than Mathlib’s `IsRegular`, which requires infinitude. Statements
about `V` in the metatheory do not assert internal satisfaction of ZF.

## AppendixA · Notation, logic and proofs

Connective and quantifier laws are semantic equivalences in classical
`Prop`. A formula context with a fresh variable is modeled by a predicate
on `ZFSet`. These substitutions do not define a syntax-level compiler.
