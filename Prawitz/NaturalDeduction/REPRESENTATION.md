# Representation review

Status: pending source access. No object language, inference system, reduction
relation, or mathematical declaration has been selected or implemented.

Lean is the metalanguage. A Lean proof of a proposition does not by itself prove
that a formula has a derivation in a source calculus. Once the source is
available, each system needs a representation and fidelity argument matching
its formulas, binding, assumptions, discharge, side conditions and rules.
Different logical strengths must remain distinguishable. Proof transformations
require enough derivation structure to state and prove the actual properties;
mere semantic truth or an inhabited proposition may lose required information.

## Existing facilities inspected

The pinned Mathlib is v4.32.1. `Mathlib/ModelTheory/Syntax.lean` provides
`FirstOrder.Language.Term`, `BoundedFormula`, substitution, relabelling and
free-variable operations. Bound variables use well-scoped de Bruijn levels.
The primitive formula constructors are falsum, equality, relation application,
implication and universal quantification. Existential quantification is defined
using negation and universal quantification; conjunction and disjunction also
use implication/negation encodings. These definitions cannot be assumed to
preserve a source calculus's primitive connectives or proof reductions.

This is a preliminary reuse assessment, not a conclusion about Prawitz's text.
Review the source before choosing reuse, adaptation, or new syntax and
derivation types. No Halmos-specific prohibition on proof objects applies here.
No guidance from AdventuresInMathematics was read or imported.

## Foundational and verification obligations

- Preserve source logical strength in the object calculus independently of
  Lean's metalogic.
- Document any metalogical use of classical choice, propositional extensionality,
  or quotient soundness. The shared checker allows only `Classical.choice`,
  `propext`, and `Quot.sound`; allowance does not establish suitability for an
  individual result.
- Register every mathematical declaration and direct readable alias. Check
  alias equality by `rfl` and transitive dependencies with `#print axioms`.
- No `sorry`, `admit`, substitute custom axioms, `native_decide`, unsafe proofs,
  or unsupported status changes. A weaker example is not a source metatheorem.

Currently there are no mathematical constants or foundational dependencies to
audit. A successful empty library build is setup validation only.
