# Representation

Yu. I. Manin, *A Course in Mathematical Logic for Mathematicians*, second edition (including the chapters by Manin and Boris Zilber). `Lean` is the metalanguage. Statements in a mathematical
model do not establish derivability in a source calculus or consistency of
an axiomatic theory. Book items use a source ID and a direct readable
abbreviation; supporting definitions are not additional coverage. The
[ledger](coverage/manifest.json) records dependencies and library references.

## Chapter01 · Introduction to formal languages

Expressions are lists; `FirstOrder.Language` encodes operation and relation
arities by families indexed by naturals, with constants of arity zero.
`Term` and `Formula` are parse trees, not claims about unique reading of
unpunctuated source lists. Set translations use the standard `ZFSet`
interpretation and arithmetic translations use `ℕ`; no derivability follows.
In 3.5 the displayed antecedent expresses transitivity of the set, not
transitivity of the relation on its members. In 3.14 the missing universal
binder of the divisor variable must not be silently inserted.
