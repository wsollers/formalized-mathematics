# Representation

Halmos/PROMPT.md is authoritative. Use ordinary Lean theorems and definitions
with Mathlib's vocabulary, lemmas, and tactics. Results are in Lean's foundations;
no derivability claim about Halmos's axioms is intended.

Use typed sets (`Set alpha`), subsets, powersets, relative complements, Cartesian
products, relations as sets of pairs, ordinary functions, restricted-domain
function predicates, indexed families, natural numbers, orders, ordinals and
cardinals wherever the statement admits that form. Use existing Mathlib notions,
not locally invented replacements. Countability includes finite sets.

Use Mathlib ZFSet for untyped statements: the eight source axioms and temporary
existence assumption, the nonexistence of a universal set, Kuratowski pairs,
set-theoretic successors and omega, and ordinal membership. Connect ordinal
sets to Mathlib Ordinal where appropriate. An ambiguous item uses the typed
form with a representation_note explaining the choice.

Where book wording differs from a Mathlib definition, prove one equivalence
bridge for that notion. Preserve the reviewed domain corrections. Definitions
already in Mathlib are aliases or recorded references. Theorems, exercises and
source axioms become ordinary Lean theorems; source axioms are results about
ZFSet. Metatheorems are documented rather than formalized.

Retain source-based declaration names and direct PascalCase aliases. Record
Mathlib references and verify every declaration's compiler axiom dependencies.
No proof-data encoding, custom Lean axioms, placeholders, native_decide, unsafe
code, implementation overrides, or saved proof-search tactics are allowed.

The owner subsequently authorized the four section 2 syntax entries explicitly:
"create the inductive definitions do not recreate FOL." For these four entries
only, Section02/Syntax.lean provides finite named-variable expressions, the seven
operators, arity-correct formation, and free occurrences. A condition is a sentence
with the indicated variable free. This narrow exception adds no interpretation,
proof calculus, or dependency from the mathematical proofs onto this syntax.
