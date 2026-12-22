# Reading the Lean statements

The namespace `Aluffi.AlgebraChapter0.ChapterNN` records the chapter. The source ID is
the declaration name; each PascalCase name is a direct abbreviation. Types model
ambient sets, `Set` models subsets, `⊆` permits equality, and `Equiv` bundles an
invertible function. Cardinality and dimension hypotheses are separate from the
choice of index type. Mathlib class instances carry the operations and their laws;
reusing a definition does not count as a proof of its consequences. Source and
library dependencies are listed separately. Definitions living in a different
universe or representation need a comparison before using a stronger statement.

## I · FunctionsAndMorphisms

Sets as objects become types, not a single universal set. `Equivalence` concerns a supplied relation; `Quotient` has the same equality rule as the class presentation. The nonempty-source assumption for extending an inverse off the image is kept in Proposition 2.1. For arbitrary categories `f ≫ g` reads as the book’s composition in reverse written order. Hom universes and object universes need not agree.

## II · GroupOrders

A multiplicative `Group` need not be commutative or finite. `orderOf` is zero for infinite order; `IsOfFinOrder` is therefore separate from the order function. Proposition 1.13 has an undefined lcm quotient at exponent zero. Its gcd version is meaningful there, so it is proved separately. Morphisms are bundled monoid homomorphisms; `⧸` on a normal subgroup gives the group quotient.

## III · RingsAndQuotients

Rings have a unit but may be trivial. `Ideal` is a left ideal in the general case, so the quotient statements retain `IsTwoSided`. The book defines prime and maximal ideals through quotient rings; the comparisons below use Mathlib’s predicates. `Module R M` uses left scalars, and `Module.Finite` means finitely generated, not finite cardinality.

## IV · FiniteGroupStructure

Prime hypotheses are `Fact p.Prime`. The book’s p-groups are finite; Mathlib’s more general `IsPGroup p G` is paired with `Finite G`. A `Sylow p G` is maximal among p-subgroups; its order is related to the exact prime power by `card_eq_multiplicity`. Acting on these objects by `g • P` is conjugation. Permutation cycle types omit fixed points, whose count is determined on a common finite carrier.

## V · DomainsAndPolynomials

A domain has both `CommRing` and `IsDomain`. UFD and PID hypotheses add `UniqueFactorizationMonoid` and `IsPrincipalIdealRing`. Root counts use a multiset, not a set. In the low-degree criterion the lower bound rules out constants and the zero polynomial. The natural-number direction of the two-squares statement uses nonnegative representatives; the converse and transport to the integer formulation remain separate.

## VI · MatricesAndBases

A basis can be indexed by a subtype of the vector space, with its inclusion as the vector family. Matrices use arbitrary finite row and column types, so the zero-size case is not excluded. Row rank is column rank of the transpose. The adjoint in the cofactor formula is the adjugate, not a Hilbert space adjoint. A finite presentation concerns generators and relations, not finite cardinality.

## VII · FieldTowers

The inclusions of a tower are `Algebra` instances compatible via `IsScalarTower`. The field degree is `Module.finrank` only in the presence of finiteness; a finitely generated algebra is not initially assumed module finite. The chapter uses Galois for finite extensions; the library’s `IsGalois` alone does not impose finiteness. Subgroups are ordered dually in the correspondence. The complex closure theorem recurs here with a different source argument, not a second library axiom.
