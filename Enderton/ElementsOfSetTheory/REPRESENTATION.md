# Representation

Herbert B. Enderton, *Elements of Set Theory*, Academic Press. `Lean` is the metalanguage. Statements in a mathematical
model do not establish derivability in a source calculus or consistency of
an axiomatic theory. Book items use a source ID and a direct readable
abbreviation; supporting definitions are not additional coverage. The
[ledger](coverage/manifest.json) records dependencies and library references.

## Chapter01 · Introduction

Use `ZFSet` for sets as elements and the iterated singleton examples,
matching Halmos. `⊆` permits equality and is distinct from `∈`. A class
is represented in the metalanguage by a predicate on `ZFSet`, without
assuming that predicate is the extension of a set. The Russell argument
does not need regularity.
