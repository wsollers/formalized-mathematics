# Representation

Yu. I. Manin, *A Course in Mathematical Logic for Mathematicians*, second edition (including the chapters by Manin and Boris Zilber). `Lean` is the metalanguage. Statements in a mathematical
model do not establish derivability in a source calculus or consistency of
an axiomatic theory. Book items use a source ID and a direct readable
abbreviation; supporting definitions are not additional coverage. The
[ledger](coverage/manifest.json) records dependencies and library references.

## Chapter01 · Introduction to formal languages

Expressions are lists; `FirstOrder.Language` encodes operation and relation
arities by families indexed by naturals, with constants of arity zero.
`Term` and `Formula` are parse trees, not claims about unique reading of
unpunctuated source lists. Set translations use the standard `ZFSet`
interpretation and arithmetic translations use `ℕ`; no derivability follows.
In 3.5 the displayed antecedent expresses transitivity of the set, not
transitivity of the relation on its members. In 3.14 the missing universal
binder of the divisor variable must not be silently inserted.

## Chapter02 · Truth and deducibility

`Fin n` shifts the source positions down by one. Mathlib bound indices
separate binding from valuation of free variables. The soundness rules
are semantic statements only, distinct from the source’s sequence
calculus. SELF is a separate syntax with arbitrary finite symbol strings
as payloads; the diagonal witnesses are evaluated using the recursive
naming rule, not a truth predicate assumed to exist. PDF 100 repeats the
label 12.6 where the surrounding numbering suggests 12.16; use a page ID.

## AppendixA · The von Neumann universe

The universe is a class, represented by the predicate of belonging to a
stage. Ordinals as pure sets are distinguished from their `Ordinal`
indices. Paragraph 17 literally displays an ascending chain; foundation
excludes descending chains only. The correction uses that direction,
without claiming that every finite chain must end in the empty set.

## Chapter03 · The continuum problem and forcing

CH and GCH are propositions, not axioms of the development. The cardinal
least-element statement needs nonemptiness, omitted in 1.2(c). The Boolean
calculations operate at the level of truth values, without postulating a
model of forcing or independence. Forcing conditions are ordered stronger
below weaker; the family of ground-model subsets is an explicit parameter.
In 5.1(III) the extraction shows equality rather than membership on the
right. The substitution claim is left open rather than silently repaired.

## Chapter04 · The continuum problem and constructible sets

The `F` operations are on pure sets. The closure argument works for any
family of unary and binary maps; it constructs a predicate on `ZFSet`, not
a proof that this predicate is a small pure set. Bounded characterizations
are proved in the ambient universe. No internal satisfaction, absoluteness,
constructibility or relative consistency result is inferred from them.

## Chapter05 · Recursive functions and Church’s thesis

Code the positive integer `x` by `x - 1 : ℕ`. Thus code zero represents
one, truncated predecessor fixes zero, and the source remainder in `[1,x]`
has code `(y - 1) % x`. Binary functions take a pair of codes. RE and
computability use Mathlib’s `Primcodable` machines; no equivalence with
Manin’s inductive description syntax or proof of Church’s thesis is assumed.
An indexed family is extended by empty fibers off its base, so the diagonal
predicate includes only base points.

## Chapter06 · Diophantine sets and algorithmic undecidability

A code `n : ℕ` denotes the positive integer `n + 1`; the graph of a
positive-valued function returns the value minus one. `Dioph` uses integer
polynomial functions in the codes. Coordinates are indexed by a type; only
finitely many enter a polynomial expression. In the positive-value theorem
the output is an actual integer, not its code. For Pell’s sequence the
library uses the actual argument and index and includes index zero;
projection is over the unused first coordinate of a four-tuple. Claims
at parameter one and polynomial continuation remain separate. Complexity
is represented by its finite upper cuts; the empty cut family represents
infinity. The comparison lemma is conditional on a class of families,
without postulating a universal or optimal interpreter.

## Chapter07 · Gödel’s incompleteness theorem

Numberings and proof codes use the predecessor of a positive integer. A
translator is implemented on valid codes by a total computable map with
arbitrary behavior elsewhere. The bridge to the source’s partial translator
is tracked separately. Expressions are lists, with zero-based positions and
ordinary (unshifted) length; the empty word is included. Membership in the
sets of truths and theorems is a metatheoretic predicate on codes. The
incompleteness implications do not assert arithmetic representability,
truth, or enumerability of a particular axiom system. Proof cost is encoded
by a monotone binary predicate meaning that a proof fits the given bound.
Unboundedly many distinct codes witness the absence of a recursive bound.

## Chapter08 · Recursive groups

A positive letter is `(i, true)`, numbered `2(i+1)` before shifting to a
natural code. The inverse uses the preceding odd number. Distinguish a word
from its class in `FreeGroup ℕ`. Recursive presentation uses a surjection
from a subgroup with RE representatives and RE kernel representatives, both
tested on reduced lists in the standard encoding. This is the quotient
presentation by the first isomorphism theorem. The computability comparison
with other compatible encodings is still open. For HNN, identify the two
embedded copies of the subgroup by an isomorphism; the book’s stable letter
is inverse to Mathlib’s. Ordinary binary free products are treated as the
case of trivial amalgamation, not a proof about arbitrary amalgams.

## Chapter09 · Constructive universe and computation

A partial map is a `PFun`; the pointed extension is exhibited on option
models. `Nat.Partrec.Code` is a concrete, denumerable programming system
for one input and one output; natural codes represent positive integers.
The compiler is proved total and preserves the entire partial value, not
just successful computations. Uniformity for arbitrary constructive worlds
is a separate problem. Graph flags and vertices are disjoint sorts (tag by
sum injections if a common ambient set is wanted). The flag permutation
of a graph isomorphism is contravariant as printed. An orientation uses
`Bool`, with true for input. The strict descent lemma is about vertex
heights, not a construction of a continuous geometric realization.

## Chapter10 · Model theory

`Language.Theory` is any set of sentences; the book’s theory in §3.1
additionally requires satisfiability and closure. A complete satisfiable
sentence set in the membership sense is `Theory.IsMaximal`, not merely
`Theory.IsComplete`. Consequence is semantic in this chapter. We use
nonempty bundled models, and keep symbols and model carriers in one universe
for cardinal comparisons. Formula instances in Exercise 2.4 are evaluated
under arbitrary assignments: the arguments already denote values of the
closed terms. For §1.2 equality is among the reflected atoms. §1.4(ii) has
the source and target assignments exchanged in print. §1.6 uses precisely
a binary addition symbol, no parameters, and the automorphism of negation.
Types are sets of formulas rather than sets of sentences with names.
The misspelled reference to §4.6 on PDF 354 is not its heading; the actual
section begins on PDF 358. The definition of principal filter on PDF 343
omits a restriction on the proposed generator and is not used here.
