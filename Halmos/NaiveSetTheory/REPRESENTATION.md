# Representation decision and proof obligations

Twenty-two source entries are now verified: nine book theorem derivations and
13 axiom/definition/primitive/notation entries, each with its prescribed direct
alias. The first-order syntax, interpretation, deduction and soundness machinery
has 134 verified supporting declarations. Source axiom declarations are formula
data with registration certificates; no global Lean set-theory axioms are added.
Book proof coverage remains partial.

Halmos studies pure, untyped sets with sets as members. A single ambient
`Set alpha` cannot replace this: it does not provide the book's same-domain
membership relation, and its universal subset is not a universal set of sets.
Use one sort of variables and a binary membership symbol, with equality in
the underlying logic. Quantifiers range over the same domain as members and
sets. Do not impose Foundation: it is not among Halmos's eight named axioms.
The target claim is derivability of an independently encoded source statement,
rather than validity only in a particular well-founded model. No mathlib
dependency is needed for this syntax-first design or installed now.

The book's source axioms are mathematical objects to account for, not a
license to introduce unchecked Lean axioms. Distinguish source schemes,
model satisfaction, and proof-theoretic derivability. In particular, proving
a conditional theorem assuming the theorem itself is not a formalization.
An abstract structure alone does not demonstrate an inhabited model. This
project will not claim model existence or consistency from such a structure.
Source-theory assumptions are encoded data used by an explicit derivation
rule, not global Lean axioms. The source propositions must be independently
encoded; defining a theorem to mean that it has a proof remains forbidden.

## Calculus requirements

1. Encode variables and formulas, with equality, membership, all connectives
   and quantifiers. Use capture-safe binding and explicit free parameters.
2. Define interpretation in a nonempty one-sorted domain with a membership
   relation. Prove renaming, substitution, and variable-freshness lemmas.
3. Encode classical first-order deduction, with explicit assumptions, equality
   rules and quantifier side conditions. Prove soundness by induction on
   derivations; merely declaring inference rules is insufficient.
4. Encode each source axiom and each formula instance of specification and
   substitution. Track actual source-axiom instances used in each derivation.
   Schemes range over encoded formulas, never arbitrary Lean predicates.
5. Introduce set constructions through proved existence and uniqueness and
   conservative definitional extensions or explicit graph formulas.
6. State each source theorem independently and construct its derivation.
   Compiler axiom audits and source-theory dependency audits are separate:
   Lean's `#print axioms` does not list assumptions in an encoded calculus.

The unused-existential-variable convention on printed page 5 uses nonempty
first-order domains. The temporary existential set assumption on printed
page 8 remains separately tracked. A semantic domain is not a universal set
represented by a member of that domain. No consistency claim is made.

## Source-specific constraints

- Extension connects equality to coincidence of members.
- Specification and substitution quantify over sentences with parameters.
  Arbitrary Lean predicates would strengthen their literal first-order forms;
  document semantics and any bridge, rather than silently changing them.
- Pairing, unions, and powers initially guarantee containing sets. Separation
  gives exact constructions and extension supplies uniqueness.
- The temporary assumption that a set exists is replaced later by infinity.
- The natural numbers include zero and are von Neumann finite ordinals,
  constructed through the least successor set. They are not positive naturals.
- Ordered pairs use the set construction in section 6. A Lean product requires
  a proved encoding bridge; functions are graphs with specified domain/range.
  Codomains are external bounds, not components of graph equality. Keep
  evaluation and direct image as distinct operations. Product projection
  maps have the precise onto and one-to-one conditions in DOMAIN_AUDIT.md.
  Partitions contain only nonempty blocks; the quotient of the empty carrier
  is empty even for its full equivalence relation.
- General intersections require the source's nonempty-family condition;
  complements are relative to a containing set, not an absolute universe.
  Section 5 separately defines E-bounded intersection, which equals E on the
  empty family. General power-set intersection identities use E on the
  original side and PowerSet(E) on the family-of-power-sets side.
- Countable includes finite sets. Preserve empty-family and empty-domain cases.
- Ordinal and cardinal arithmetic are different operations. The final section
  defines cardinals through initial ordinals, rather than merely declaring
  them to be arbitrary equinumerosity classes.

The triple notation permits repeated entries, but the eight-subset assertion
on printed page 20 uses a three-element set. Its cardinality statement will
explicitly require three distinct entries. The exact pair power-set formula
does not require distinctness. Finiteness and exponentiation forward
references now have inventoried dependencies in the later arithmetic sections.

Choice, Zorn's lemma, well ordering, and recursion need explicit dependencies.
The final-page continuum hypotheses must be recorded as hypotheses/conjectures,
not silently promoted to theorems or assumptions used to prove other results.
The historical consistency discussion needs separate metamathematical scope.

The compiler audit permits only Lean's standard `propext`, `Classical.choice`,
and `Quot.sound`; it rejects custom axioms and proof placeholders. The logic helper declarations have passed this compiler audit. Source-formula occurrence tracing is now proved; representation-equivalence
proofs for later set constructions remain outstanding.

## Implemented logic boundary

`Foundation/Logic.lean` uses natural-number de Bruijn indices: zero names the
innermost bound variable, and each binder shifts the remaining indices. Since
the language has no function or constant symbols, every term is a variable;
`Rename` therefore implements the full term-substitution operation for this
language. `Lift` fixes a newly bound zero and shifts the substitution of outer
variables. `InterpretRename`, `InterpretInstantiate`, and `InterpretShift` prove
the semantic bridges used by the quantifier rules.

`Derivation theory context p` is explicit proof data. The finite `theory` list
contains formulas supplied by a source rule; `ModelsTheory` requires every
listed formula to hold under every valuation. It therefore interprets open
theory entries by universal closure. Later source schemes must instantiate
encoded formulas and supply the finite list actually used. The open `context`
has a single valuation and is distinct from universally valid theory instances.

Universal introduction proves the body from the entire context shifted under
a binder. It cannot generalize over an unshifted open assumption. Equality
elimination transports an instantiated formula along equality of variable
values. Classical double-negation elimination is explicit; disjunction and
existence are derived classical encodings with proved semantic equivalences.
`Soundness` is an induction over all constructors, with a nonempty-domain
hypothesis and no set-theory assumptions hidden in the rules.

`NoLogicalContradiction` uses a concrete singleton structure to rule out an
empty-theory contradiction. `NoCapturedGeneralization` uses a two-element
structure to refute a capture-unsafe inference. These checks are not proofs of
consistency, model existence, or completeness for Halmos's source theory.

Still required: further closedness bookkeeping, syntactic substitution laws
for manipulating derivations, and conservative definitions. The sound calculus is infrastructure;
no source entry is promoted to verified because this module compiles.

## Remaining metatheory targets

For the earlier-axiom insufficiency claim, the proposed countermodel is
`V_(omega+omega)` inside an explicitly assumed ambient ZFC model. The seven
pre-Substitution source axioms exclude Foundation; a countermodel may satisfy
Foundation without adding it to the target theory. The source relation collects
pairs `(n,x)` where `x` belongs to the range of the finite omega-successor
sequence of length `n`. Its second-coordinate range has ranks cofinal in
`omega+omega`, so collecting it would violate the proposed model's rank bound.
Proving that statement requires internal formula encodings, rank arguments,
and verification of every earlier scheme instance. The standard rank-model
approach is described in the [Bonn set-theory notes](https://www.math.uni-bonn.de/ag/logik/teaching/2017SS/Models%20Of%20Set%20Theory%201/Aktuelles_Skript_Models.pdf).
It remains an open implementation/scope issue, not a discharged assumption.

For the historical CH claim, the external reference result is relative
consistency: `Con(ZF)` implies `Con(ZFC + GCH)`. See the [discussion of Godel's
constructible-universe proof](https://plato.stanford.edu/entries/goedel/).
A formal translation must then relate that encoded theory to Halmos's eight
source axioms and CH sentence. The stronger ambient consistency antecedent is
not silently replaced by `Con(Halmos)`. No unconditional consistency theorem,
CH proof, or GCH proof is asserted. This issue remains open until the exact
encodings and translation obligations are fixed.

## Source dependencies and first five source principles

`Foundation/Dependencies.lean` computes `UsedSources` from source leaves in
an explicit derivation. It retains repeated occurrences. `UsedSourcesInTheory`
proves every occurrence came from the supplied theory. `RebaseDerivation` and
`PruneDerivation` reconstruct the same conclusion using any theory containing
those occurrences, including just the occurrence list. `UsedSourcesSoundness`
therefore needs models of only the used formulas. This is a source-formula
dependency check, separate from Lean's compiler axiom audit. It does not yet
attach source-manifest identifiers to each occurrence.

Two kernel-checked regressions show that an unused false theory entry does not
appear in the list and that using the same source twice records it twice.
Pruning is a noncomputable proof-object transformation; occurrence extraction
itself is executable and does not inspect semantic truth or assume a conclusion.

`Foundation/SourceAxioms.lean` encodes Extension (PDF 10), Specification (14),
Pairing (17), Unions (20), and Powers (27). Each encoding has a proved semantic
biconditional with an independently written mathematical statement. Pairing,
Unions, and Powers supply containing sets only; exact set constructions still
require Specification and uniqueness still requires Extension.

For Specification, the input formula has distinguished variable zero for the
element and variable one for the ambient set, with arbitrary remaining free
parameters. Inserting the subset witness shifts the condition past that new
variable. `SpecificationValuation` proves the condition cannot depend on that
witness, even under nested binders. `FreeOccurs` and the source-instance register
retain the source's explicit convention that the element variable occurs free.
The semantic bridge holds for any formula, but registration enforces the
source condition. No scheme over arbitrary Lean predicates is introduced.

`EarlySourceInstance` accepts only these five principles, and `UsedEarlySources`
proves that pruning preserves this restriction. The early register remains available as a
restricted theory; the full register below includes the remaining three named
principles. The temporary existence statement now has a separate logical
derivation. Source inventory entries reference verified declarations, direct
aliases and encoding helpers. No global Lean axiom or set-theory model has
been introduced.

## Graphs and the remaining three named axioms

`Foundation/GraphEncoding.lean` defines formula macros and independently written
semantic predicates for exact unordered pairs, Kuratowski ordered pairs,
graph values, and function graphs. Every macro has a proved interpretation
biconditional. A function graph contains only ordered pairs, is total on its
specified domain, is globally single-valued, and has no values outside that
domain. The explicit last condition avoids relying on unproved pair-coordinate
uniqueness during this encoding stage. `GraphDomainExact` proves the domain
biconditional; `EmptyDomainGraphEmpty` rules out junk in an empty-domain graph.
The usual existence/uniqueness and conservative-definition bridges from earlier
source axioms still require derivations. These formulas do not assert those
bridges or introduce set constructors as primitive function symbols.

`Foundation/RemainingAxioms.lean` expands Infinity into existence of a set
containing an empty set and an exact successor of every member. Empty sets and
successors use membership formulas, with no primitive numerals or successor
functions. Uniqueness will be supplied from Extension in the derivation layer.

Choice uses an actual family graph on a nonempty index set, with nonempty
values, and asserts a selection graph on exactly the same domain whose value
belongs to each family value. It does not silently replace the source axiom by
an assertion about arbitrary Lean families, and it does not drop the source's
nonempty-index hypothesis. Empty-index products remain a separate theorem.

Substitution takes an encoded formula with distinguished indices for the fiber
element, input, and ambient input set, followed by free parameters. The
antecedent requires each fiber to exist as a set; the conclusion supplies a
function graph whose values are those whole fibers. `FiberValuation` proves
that the fiber witness is fresh, and `FiberGraphValuation` proves that inserting
the function graph preserves the condition's parameters. `SubstitutionMeaning`
checks the complete formula against the independently written semantic claim.
It is not the relation of individual input/element pairs and is not a scheme
over arbitrary Lean predicates.

`SourceInstance` registers the five early principles plus Infinity, Choice,
and formula instances of Substitution. `UsedRegisteredSources` verifies that
source-dependency pruning preserves this full register. All eight source
inventory entries link their checked source declarations, aliases and encoding
bridges. Their verification counts source axiom data, not derived theorems;
book theorem counts are reported separately.

## First integrated source declarations and derivations

`SourceDeclarations.lean` exposes the eight named source principles at their
manifest-prescribed declaration names and PascalCase aliases. Registration
certificates connect them to `SourceInstance`. The temporary existence statement
is encoded separately as existence of a self-equal object. Its proof object uses
only nonempty-domain logic; it does not add a ninth rule to the named register.

`Section01/Basic.lean` defines the source membership/equality notation and the
inclusion/proper-inclusion formulas, with semantic bridges. Six theorem formulas
are written independently of their derivations. The source declarations return
explicit `Derivation` objects rather than conditional assertions assuming the
conclusion. Three equality laws and two inclusion laws have empty theory lists;
inclusion antisymmetry has exactly `[ExtensionSentence]`. The computed occurrence
lists are verified by `BasicProofsUseNoSource` and
`AntisymmetryUsesOnlyExtension`; registration of the latter is also proved.

The coverage metadata links each theorem to its independent statement, semantic
bridge, and source-use audits. The checker rejects verified theorem entries
missing verified helpers for those roles or carrying invalid source-use IDs.
Those checks complement compiler verification; they are not an automatic proof
that prose and formal statements agree. The semantic bridges and source review
provide that inspectable boundary. Axioms remain explicitly counted as encoded
source assumptions, separate from the nine derived book theorems.

## Proof reuse, existential rules, and the empty set

`Foundation/ContextRules.lean` derives context weakening without changing the
available source theory. `WeakenPreservesSources` proves equality of the exact
source-occurrence lists, not merely inclusion. `ClosedInContext` specializes
this operation to closed proofs. Existential introduction and elimination are
proof-object transformations built from the existing classical calculus; each
has a proved source-occurrence equation. Elimination's branch shifts both the
open context and desired conclusion under a fresh witness. No rule is added
to `Derivation`, and soundness continues to follow from the existing theorem.

Equality iff mutual inclusion reuses the prior antisymmetry derivation in its
reverse direction; its forward direction uses equality substitution. Its exact
source list is one Extension occurrence. The source statement and semantic
bridge remain independent of the proof object.

`Section03/Empty.lean` uses Specification with the encoded condition `x != x`.
The condition has a free element variable and is checked against the scheme
register. A specified fiber cannot have a member, since that would imply a
self-inequality. The derived existential rules then produce the closed empty-
set existence statement. Its exact source list has one Specification instance;
nonempty-domain logic supplies an arbitrary ambient set without an extra
source assumption. A separate derivation proves uniqueness using Extension.

These are existence and uniqueness of an object satisfying the empty-membership
formula. A new object-language constant for that set has not yet been introduced;
its conservative definition remains the next obligation. No external choice of
an empty-set interpretation is being counted as a book proof.
