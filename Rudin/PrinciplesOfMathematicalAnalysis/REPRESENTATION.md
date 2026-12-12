# Representation and foundations

## Scope and reuse

Use the pinned Mathlib v4.32.1 and Lean v4.32.1. This formalization gives
source-level declarations and direct descriptive aliases, with original labels,
reviewed statements, source spans and dependencies in the coverage registers.
Definitions are counted separately from propositions; the verified item count
is not a theorem count. Source axioms describing a field are properties of
Mathlib structures, not new Lean axioms. No proof placeholders are admitted.

The initial implementation follows source order through Proposition 1.18.
The entire body has a paragraph-candidate register, but its full mathematical
inventory is unfinished. Only image-reviewed items are eligible for proofs or
verification. Unreviewed paragraphs are never promoted by successful compilation.

## Chapter 1

- **1.1–1.2:** Use `ℚ`, the actual sets of positive rationals with square below
  or above two, and Rudin's rational transformation `(2*p+2)/(p+2)`. Prove both
  displayed identities, strict improvement, and absence of extrema. The
  irrationality conclusion reuses Mathlib's rational-square criterion and
  primality of two; it does not formalize the book's parity proof as separate
  source results. No real square root is used to replace the rational witnesses.
- **1.3–1.4:** Use `Set α` and `ℚ`. The source's inclusion notation is non-strict
  (`⊆`); proper inclusion is `⊂`. Membership, emptiness, inclusion and equality
  are mapped to existing definitions with characterization lemmas. Carrier
  types retain the source's generality without constructing a universal set.
- **1.5–1.7:** `IsStrictTotalOrder` consists of irreflexivity, transitivity and
  trichotomy. Irreflexivity and transitivity give asymmetry, so its trichotomy
  is exclusive as required by 1.5. `OrderedSetStructure` packages this relation
  on a carrier. Subsequent lemmas use the equivalent `LinearOrder` interface;
  bounds are the existing `upperBounds`, `lowerBounds`, `BddAbove`, `BddBelow`.
  Results valid for arbitrary preorders/partial orders are generalized where
  this does not lose the source case. No carrier is assumed nonempty unless
  the source statement needs that hypothesis.
- **1.8–1.11:** Use `IsLUB` and `IsGLB`, with proofs of the source's strict
  characterization and uniqueness. The least-upper-bound property is an
  explicit proposition over nonempty bounded-above sets. Theorem 1.11 uses
  only this hypothesis on a linear order, not an assumed complete lattice or
  real-number instance. Empty and unbounded subsets do not acquire artificial
  suprema. Example 1.9(c) is the rational set of reciprocals of positive
  integers; index `n+1` avoids zero and lists exactly the source's sequence.
- **1.12–1.18:** `Field F` supplies the carrier operations and laws. Typed
  binary functions express closure (A1 and M1); the remaining clauses are
  explicit checked consequences of the structure. Mathlib uses total inverse
  with inverse zero equal to zero; source statements involving reciprocal
  cancellation retain the nonzero hypothesis. Notation 1.13(a) is checked for
  all displayed finite expressions; its ellipses denote the standard repeated
  operations, not additional analytic claims. Proposition 1.14 needs only
  `AddCommGroup`; 1.15 uses `CommGroupWithZero`. Ordered fields use `Field`,
  `LinearOrder`, and `IsStrictOrderedRing`, and both of 1.17's compatibility
  clauses are exposed explicitly. The source's distinction between arbitrary
  and ordered fields is retained.

Theorem 1.19 and the chapter appendix require separate review of the existence
statement and Dedekind-cut construction. Reusing Mathlib's real field must not
be counted as a proof of every step in the source's particular construction.
Later complex numbers, Euclidean spaces, topology and integration have not yet
received a representation decision.

## Compiler checks and foundational assumptions

The Rudin checker reuses the existing declaration registration, direct-alias
check, compiler `#check`, definitional alias equality (`rfl`), and transitive
`#print axioms` audit. Only `propext`, `Classical.choice`, and `Quot.sound` are
allowed. Mathlib's quotient-based rationals, set extensionality and classical
order reasoning can introduce these dependencies even for definitions or
elementary statements. The per-constant report is
`.lake/rudin-coverage/verification.json`; do not interpret source simplicity as
an axiom-free dependency report. No additional foundational axioms are added.

Source-image review checks fidelity; Lean compilation checks the stated formal
claims. Neither check substitutes for the other, and no complete-book claim
is made while source review or mathematical proofs remain unfinished.
