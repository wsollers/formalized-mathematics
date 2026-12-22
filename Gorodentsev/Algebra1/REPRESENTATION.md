# Reading the Lean statements

The namespace `Gorodentsev.Algebra1.ChapterNN` records the chapter. The source ID is
the declaration name; each PascalCase name is a direct abbreviation. Types model
ambient sets, `Set` models subsets, `⊆` permits equality, and `Equiv` bundles an
invertible function. Cardinality and dimension hypotheses are separate from the
choice of index type. Mathlib class instances carry the operations and their laws;
reusing a definition does not count as a proof of its consequences. Source and
library dependencies are listed separately. Definitions living in a different
universe or representation need a comparison before using a stronger statement.

## 1 · FiniteMaps

Subset counts use `Set X`; inverse claims distinguish `Function.LeftInverse` from `Function.RightInverse`. Lemma 1.1 as printed omits a nonempty-domain hypothesis: the empty-to-singleton map is a counterexample. The corrected implication and obstruction are separate from the open original. Chain completeness is not a complete lattice.

Exercise 1.2 uses the induction principle for binary set expressions: a property of the two projections preserved by pointwise intersection and union must hold of every such expression. Containing the shared point at a fixed pair of inputs is one such property, and difference fails it. The selected hint records the stronger two-member closure calculation.

## 2 · Residues

`NonUnitalCommRing` retains rings without a distinguished unit. `IsCoprime` is Bézout coprimality rather than just absence of common factors. Integer congruence uses `Int.ModEq`. A ring map in this chapter need not preserve one; the field embedding assertion is not silently specialized to unital maps.

## 3 · PolynomialRoots

Series and polynomials are distinct. `Polynomial.roots` records multiplicity. A `Finset` of evaluation points is used for distinct roots, so the zero polynomial is explicitly excluded from the root bound. Finite multiplicative subgroups lie in the units.

## 4 · LocalFractions

`Localization` works even with zero divisors; a third denominator must witness cross-product equality. `bernoulli` uses negative one half at index one, unlike `bernoulli'` in the Todd series. Formal-series identities are not replaced by analytic convergence results.

## 5 · IdealTheory

Ideal multiplication closure means membership in the ideal, not just the ambient ring. `IsNoetherianRing` packages finite generation in Mathlib. The statements about factorization separate the ambient integral domain from its unique-factorization instance. A commutative ring is not assumed nontrivial automatically.

## 6 · Dimensions

Unital scalar actions are `Module`; `Module.rank` is cardinal-valued, while dimension equalities in finite dimension use `Module.finrank`. The dimension identity does not require the ambient space to be finite. Congruence is explicitly subtraction into a submodule.

## 7 · Duality

Use the algebraic dual `Module.Dual`, not the continuous dual. `dualCoannihilator` takes a subset of the dual back to the original space without confusing it with the double dual. The matrix size uses finite index types.

## 8 · MatrixProducts

Matrix dimensions may be any finite index types. Transposition reverses products over a field; multiplication retains factor order in the noncommutative chapter section. Uniqueness of a putative multiplicative identity does not require the ambient ring to have one.

## 9 · Determinants

Use `Matrix.det` over a commutative unital ring. The inverse formula assumes an invertible determinant, not merely a nonzero one. `aeval` uses scalar matrices for coefficients of the characteristic polynomial.

## 10 · EuclideanGeometry

Use the real inner product and its induced norm, not the sup norm on a product. A finite-dimensional summand admits orthogonal projection even in an incomplete ambient space. The projection characterizations remain distinct obligations.

## 11 · ProjectiveCoordinates

`Projectivization` quotients nonzero representatives. Its equivalence with the book's lines is recorded explicitly. Finite projective counts are indexed by the dimension of the vector space, one higher than the projective dimension. Polynomial evaluation over infinite fields does not give injectivity over arbitrary finite fields.

## 12 · Groups

Group maps use the bundled type `G →* H`. The right regular action uses multiplication on the right by the inverse. Subgroup and element orders are expressed via `Nat.card` and `orderOf` with finiteness assumptions explicit.

## 13 · GroupPresentations

The free group lift retains the actual homomorphism and uniqueness. Group order is `Nat.card`. Nontriviality is necessary for the center conclusion, and Sylow indices give the prime-free part of the finite group order. Simplicity uses cardinality at least five.

## 14 · Torsion

Torsion over a domain means annihilation by a nonzero scalar. `Submodule.torsion` uses non-zero-divisors, identified with nonzero elements here. Free-module rank is cardinal-valued, and the inequality in a finite-rank ambient module uses `finrank`.

## 15 · Eigenvectors

An operator lives in `Module.End`. Spectrum in the base field means eigenvalues, not a list with algebraic multiplicities. Existence over an algebraically closed field needs a nonzero space. Distinct eigenvalues are witnessed by an injective indexing function.

## 16 · BilinearPairings

`LinearMap.BilinForm` is curried in the first slot. The right correlation therefore uses `flip`; its image dimension must not be identified with other ranks without proof. The odd-size determinant argument needs two nonzero in the field. The basic identities do not require this restriction.

## 17 · Polarization

The book starts with quadratic polynomials. Statements here concern their evaluated quadratic maps; the polynomial comparison remains open. `QuadraticMap.associatedHom` includes the factor one half, unlike `polarBilin`. `[Invertible (2 : K)]` enforces the characteristic restriction.

## 18 · ScalarRestriction

For realification the carrier is unchanged. On the two real coordinates of a complexified space, conjugation reverses the second component. The textbook uses complex linearity in its first argument, whereas Mathlib uses linearity in the second; the displayed pairings reverse the arguments.

## 19 · HermitianAdjoints

The book pairing of `u,w` is `⟪w,u⟫_ℂ`. Adjoint statements here are about finite-dimensional linear maps, not unrestricted adjoints on incomplete spaces. The printed norm-recovery formula on PDF 494 needs a separate source check: its extracted right side is real while a complex pairing need not be.

## 20 · QuaternionNorm

Use `Quaternion ℝ` for the four-coordinate algebra and `star` for quaternionic conjugation. The real-valued squared norm is distinguished from its scalar embedding in the algebra. Equivalence with the matrix realization, the covering homomorphism and the Hopf construction still need separate proofs.
