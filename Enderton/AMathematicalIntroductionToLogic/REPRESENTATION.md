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
