# Representation decision and proof obligations

No Halmos book declaration has been implemented. The selected approach is
explicit first-order syntax and checked derivations from Halmos's registered
axioms. This is a design decision, not a completed calculus or soundness proof.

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
does not require distinctness. Finiteness and exponentiation are forward
references whose later source dependencies still need to be audited.

Choice, Zorn's lemma, well ordering, and recursion need explicit dependencies.
The final-page continuum hypotheses must be recorded as hypotheses/conjectures,
not silently promoted to theorems or assumptions used to prove other results.
The historical consistency discussion needs separate metamathematical scope.

The compiler audit permits only Lean's standard `propext`, `Classical.choice`,
and `Quot.sound`; it rejects custom axioms and proof placeholders. No axiom
dependency or representation-equivalence proof is claimed at this checkpoint.
