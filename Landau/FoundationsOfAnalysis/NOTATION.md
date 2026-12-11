# Notation and terminology accounting

These source items specify syntax or names, rather than propositions requiring
proof. They are documented separately from verified mathematical declarations.
No placeholder theorem or vacuous proposition is attached to them.

## I.S1.convention.P016L005O01

SRC-000372, printed p. 2, PDF 16, Librarian line 5.

Consecutive equalities are a conjunction of adjacent equalities. Lean represents the premises separately or with `And`; `calc` expresses an equality chain. The mathematical transitivity consequences are separately proved in `ChainedEqualityConsequences`.

## I.S1.convention.P016L023O01

SRC-000372, printed p. 2, PDF 16, Librarian line 23.

Parentheses delimit arguments and subexpressions in Lean syntax. Successor is a function application, with parentheses around compound arguments when needed. The associated mathematical congruence assertion is separately proved as `SuccessorRespectsEquality`.

## I.S3.convention.P025L011O01

SRC-000372, printed p. 11, PDF 25, Librarian line 11.

Mixed comparison chains mean the conjunction of their adjacent comparisons. The Lean statements use separate hypotheses or conjunctions. The additional nonadjacent comparisons are proved in `ChainedInequalityConsequences`.

## II.S3.terminology.P040L033O01

SRC-000372, printed p. 26, PDF 40, Librarian line 33.

Summands names the two operands of fraction addition (Definition 13). It introduces no additional predicate or object. The mathematical class-independence remark is formalized separately.

## II.S4.terminology.P045L039O01

SRC-000372, printed p. 31, PDF 45, Librarian line 39.

Factors names the operands of fraction multiplication (Definition 15). It introduces no additional predicate or object. The mathematical class-independence remark is formalized separately.

## V.S8.convention.P129L030O01

SRC-000372, printed p. 115, PDF 129, Librarian line 30.

The bound index of a finite fold may be renamed. Lean functions bind their index explicitly, and alpha-renaming a bound variable does not change the function. This does not assert a permutation theorem; the actual reindexing theorem is Theorem 283.

## V.S8.convention.P136L041O01

SRC-000372, printed p. 122, PDF 136, Librarian line 41.

The source ellipsis is an informal spelling of the finite sum or product over the specified interval. Lean uses Definitions 69 and 70, including their finite domains and nonempty-interval hypotheses, instead of introducing a parser for ellipses.

## V.S8.convention.P136L062O01

SRC-000372, printed p. 122, PDF 136, Librarian line 62.

An unparenthesized string of additions is grouped to the left. The Lean fold recursion explicitly adds each next term to the previous partial sum. Associativity and index independence are mathematical results, already proved separately.

## V.S8.convention.P136L066O01

SRC-000372, printed p. 122, PDF 136, Librarian line 66.

A string of factors is evaluated by repeated multiplication, with grouping supplied by the finite-fold recursion. The source letters in the displayed long product are dummy operands, not new constants.

## V.S8.convention.P137L005O01

SRC-000372, printed p. 123, PDF 137, Librarian line 5.

Mixed addition/subtraction notation expands subtraction to addition of the negative, then uses left association. This is the meaning of Definition 61 and Theorem 218, used inside the finite-addition convention.

## I.S1.convention.P015L013O01

SRC-000372, printed p. 1, PDF 15, Librarian line 13.

Small italic letters denote positive natural numbers unless another domain is specified. Lean binds variables with explicit types; `Natural` excludes zero. Later chapters explicitly change the types of letters as Landau constructs further number systems.
