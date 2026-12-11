# Representation requirements

No Halmos book declaration has been implemented. The following choices must
be resolved explicitly before claiming a faithful formalization.

Halmos studies pure, untyped sets with sets as members. A single ambient
`Set alpha` cannot replace this: it does not provide the book's same-domain
membership relation, and its universal subset is not a universal set of sets.
Use a justified iterative set model with explicit universe levels, or a
first-order theory with its syntax and derivations represented in Lean.
If mathlib is used, pin a Lean-4.32.1-compatible revision and prove or cite the
exact representation bridges. No mathlib dependency is currently installed.

The book's source axioms are mathematical objects to account for, not a
license to introduce unchecked Lean axioms. Distinguish source schemes,
model satisfaction, and proof-theoretic derivability. In particular, proving
a conditional theorem assuming the theorem itself is not a formalization.
An abstract structure alone does not demonstrate an inhabited model.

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
- General intersections require the source's nonempty-family condition;
  complements are relative to a containing set, not an absolute universe.
- Countable includes finite sets. Preserve empty-family and empty-domain cases.
- Ordinal and cardinal arithmetic are different operations. The final section
  defines cardinals through initial ordinals, rather than merely declaring
  them to be arbitrary equinumerosity classes.

Choice, Zorn's lemma, well ordering, and recursion need explicit dependencies.
The final-page continuum hypotheses must be recorded as hypotheses/conjectures,
not silently promoted to theorems or assumptions used to prove other results.
The historical consistency discussion needs separate metamathematical scope.

The compiler audit permits only Lean's standard `propext`, `Classical.choice`,
and `Quot.sound`; it rejects custom axioms and proof placeholders. No axiom
dependency or representation-equivalence proof is claimed at this checkpoint.
