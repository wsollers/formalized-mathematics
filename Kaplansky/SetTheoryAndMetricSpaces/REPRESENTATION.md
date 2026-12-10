# Representation requirements

No book declarations are implemented yet. These are constraints on the future
formalization, not claims of verified equivalences.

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
their use when actual implementations are introduced. No use is claimed now.
