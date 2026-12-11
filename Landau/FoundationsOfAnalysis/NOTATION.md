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

## II.S5.convention.P049L009O01

SRC-000372, printed p. 35, PDF 49, Librarian line 9.

Capital italic letters denote rational numbers unless stated otherwise. Lean variables in this section carry the `Rational` type of positive fraction classes.

## II.S5.convention.P055L064O01

SRC-000372, printed p. 41, PDF 55, Librarian line 64.

From this point natural-number symbols refer to the corresponding positive integer classes, and the arithmetic discussion takes place in the rational domain. Lean keeps the earlier types and uses `definition_26` explicitly; the structural correspondence theorem proves the justification for this identification.

## II.S5.convention.P056L047O01

SRC-000372, printed p. 42, PDF 56, Librarian line 47.

The fraction-bar notation now denotes rational division. `definition_27` is rational division; the proved integer-quotient agreement identifies it with the earlier fraction class on positive integer arguments. The accompanying converse representation assertion remains a separate proved record.

## III.S1.convention.P057L027O01

SRC-000372, printed p. 43, PDF 57, Librarian line 27.

Small Greek letters denote cuts unless otherwise specified. Lean binds these variables with type `Cut`; later changes of domain use their corresponding explicit types.

## III.S4.convention.P071L030O01

SRC-000372, printed p. 57, PDF 71, Librarian line 30.

A capital italic letter with an asterisk denotes the cut of positive rational numbers below that rational. Lean uses `definition_37 R : Cut`, so this notation changes the type from `Rational` to `Cut`.

## III.S5.convention.P075L010O01

SRC-000372, printed p. 61, PDF 75, Librarian line 10.

Small italic letters with asterisks denote integral cuts. Lean uses the IntegralCut subtype and integralCutOfNatural embedding, retaining the distinction from positive integers.

## III.S5.convention.P077L050O01

SRC-000372, printed p. 63, PDF 77, Librarian line 50.

Rational and integer names are transferred to their corresponding cuts. Lean retains the old types for membership in cuts and uses definition_41 explicitly. RationalCutStructuralCorrespondence supplies the bijection and preservation of comparison and arithmetic; Theorem 156 supplies the integral-cut Peano structure.

## IV.S1.convention.P083L029O01

SRC-000372, printed p. 69, PDF 83, Librarian line 29.

Capital Greek letters denote real numbers unless otherwise specified. Lean binds these variables with type RealNumber; small Greek letters continue to denote positive cuts when used as magnitudes.

## V.S1.convention.P106L025O01

SRC-000372, printed p. 92, PDF 106, Librarian lines 25 and 59.

Small German letters denote complex numbers. The letters n and e are reserved for the complex zero and one introduced in Definitions 58 and 59. Lean uses ComplexNumber, definition_58, and definition_59 rather than relying on typography to distinguish these domains.

## V.S8.convention.P137L021O01

SRC-000372, printed p. 123, PDF 137, Librarian line 21.

After the signed interval formulas, small italic letters again denote positive integers for the remainder of section 8. Theorems 287–289 and their induction sets use ChapterI.Natural.

## V.S10.convention.P146L043O01

SRC-000372, printed p. 132, PDF 146, Librarian line 43.

Real numbers are identified with their corresponding complex pairs. Lean retains RealNumber as the coordinate type and uses definition_72 explicitly. RealComplexStructuralCorrespondence proves the required bijection and preservation laws; Definition 72 transfers all six classifications. The complex zero and one retain the names definition_58 and definition_59, corresponding to the source replacement of n and e by 0 and 1.

## V.S10.convention.P147L003O01

SRC-000372, printed p. 133, PDF 147, Librarian line 3.

Complex numbers may now be denoted by letters of any alphabet. Lean uses typed ComplexNumber variables; the distinguished imaginary unit is definition_73.

## V.S10.convention.P147L031O01

SRC-000372, printed p. 133, PDF 147, Librarian line 31.

The pair brackets may be replaced by canonical notation u+v i. Lean uses canonicalForm; Theorem 301 proves existence and uniqueness, and the concluding unnumbered formulas verify equality and arithmetic in that notation.
