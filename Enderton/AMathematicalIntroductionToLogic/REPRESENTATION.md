# Representation

Herbert B. Enderton, *A Mathematical Introduction to Logic*, second edition. `Lean` is the metalanguage. Statements in a mathematical
model do not establish derivability in a source calculus or consistency of
an axiomatic theory. Book items use a source ID and a direct readable
abbreviation; supporting definitions are not additional coverage. The
[ledger](coverage/manifest.json) records dependencies and library references.

## Chapter00 · Useful facts about sets

Typed subsets use `Set α`, as in Halmos. The untyped ambiguity in 0A
needs actual Kuratowski pairs: `foldl` appends one outer coordinate at a
time, and equal-length tails may be cancelled. For the cardinal counts,
nonempty words use a head and a list tail; the empty word is not added.
`Countable` includes finite types. Theorems on cardinals use choice.

## Chapter01 · Sentential logic

`Wff S` is an object-language syntax tree over an arbitrary set of
sentence letters (use a subtype for a restricted alphabet). The four binary
connectives are tags, not meta-level connectives. Classical propositions
encode the two truth values extensionally; equality uses `propext`.
The semantics ranges over assignments on the given alphabet. Relating
these trees to parsing the original character strings remains separate.

## Chapter02 · First-order logic

Use Mathlib’s equality language and nonempty structures. Formula free
variables are external names and bound variables are intrinsically scoped.
Substitution below is simultaneous, capture avoiding; specializing it to
one free variable does not settle the separate printed-string parsing
problem. `Consequence` quantifies over structures and assignments in a
fixed metatheoretic universe (arbitrary `Type u`). The compactness records
for sentences do not assert compactness of arbitrary open formulas.
`Generated` takes both the premises and logical basis as parameters;
its induction principle is not a soundness or completeness theorem.

## Chapter03 · Undecidability

`ComputablePred` and `REPred` concern encoded inputs, not Lean’s
`Decidable` instance. A program is a `Nat.Partrec.Code`; a halting event
is the domain predicate of its partial evaluation. Rice is stated for
extensional sets of program indices. These statements concern Mathlib’s
numbering, not a proof that the book’s syntax numbering agrees with it.
The arithmetical representation theorems are tracked separately.

## Chapter04 · Second-order logic

Use full semantics (all predicates and functions). A matrix in a
comprehension instance is its interpretation with all other parameters
fixed. This dependency discipline excludes the new bound variable.
The categoricity argument uses the intended universally quantified
individual variables in S2 (PDF 300:9 appears to have a capital X);
the literal OCR reading remains open. The finite-spectrum obstruction
is a semantic component only, not the syntax theorem 41A. General
pre-structures use specified domains rather than silently quantifying over
all predicates.
