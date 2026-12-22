# Representation

Declarations live under `Lang.UndergraduateAlgebra`. Names starting with a PDF row
refer to unnumbered material. PascalCase abbreviations are direct aliases;
there is no second proof or duplicate coverage credit. Dependencies name
other source records; `mathlib` lists principal reused declarations.
Standalone proofs using only library facts have no local prerequisites.

## Chapter01

Positive counts use `ℕ` with a positivity condition or a shift by one.
Multiplying sums by the positive denominator avoids division in ℤ. Ordinary
inclusion is `⊆`, proper inclusion `⊂`; `Int.ModEq` uses integer remainders.
Division returns the canonical pair together with the characterization of all
solutions. No conjecture is taken as a premise. For open exercises the
inclusive PDF range includes the instructions and any following hints;
separate subparts start at the letter where recoverable. Some OCR rows
interleave neighboring columns, so consult the rendered exercise before
attempting a numerical answer.

## Chapter02

Use bundled homomorphisms `G →* H` and equivalences `G ≃* H`.
`Nat.card` is only interpreted as order for finite groups; the finite-order
witness is positive. For the subgroup chain `K ≤ H ≤ G`, `K.relIndex H`
means the index of K in H. The product has coordinatewise multiplication.

## Chapter03

Rings are unital, not necessarily commutative. `Ideal R` is a left
ideal; quotients require two-sidedness. Lang's integral rings are
commutative domains. `IsField` states the field property without choosing
an inverse operation. The kernel and quotient results in §3 are reused in
exercises 18–19. A fraction field is specified by its universal embedding,
not by exposing a choice of representatives.

## Chapter04

`Polynomial.degree` has codomain `WithBot ℕ`, so zero has degree `⊥`.
`roots` counts multiplicity and bounds distinct roots as well. In §1 the
interpolation argument uses all field elements as nodes. `IsPrincipalIdealRing`
only asserts principal generation, hence the additional domain assumption
for the PID theorem. The irreducibility version of Gauss's lemma does not
yet return the two scaling factors for a particular factorization. The
conjectures in §10 are not used as background facts.

## Chapter05

A finite family is indexed by a finite type, including the empty
family. A basis is bundled as `Module.Basis`, linear maps use `→ₗ`, and
finite dimensions are `Module.finrank`. The rank-nullity exercise uses
the **domain** for the left side: a map to a different space does not
in general compute the dimension of its codomain. For the matrix version
vectors are functions on a finite index type. `HasEigenvector` includes
nonvanishing; `eigenspace` itself contains zero.

## Chapter06

`Matrix.GeneralLinearGroup` is the group of units of the matrix ring.
The special subgroup is the kernel of the determinant homomorphism with
values in units, so its elements also live in GL. In Exercise 1.4 a square
matrix acts as an endomorphism of the coordinate space; the argument works
on arbitrary vector spaces. The finite group count records the first product
only; its rearrangement is outstanding. Commutator identities are proved
in the full matrix algebra and so apply in particular to trace-zero matrices.

## Chapter07

Extensions are `Algebra F E` structures on fields, not inclusions of
underlying types. The selected embedding of F in the algebraic closure
is part of that structure. `IntermediateField` records subextensions,
and the bottom intermediate field is the image of F. The degree is the
finite vector-space dimension; the embedding count uses separability,
provided in characteristic zero. Distinguish the relative field
`algebraicClosure ℚ ℂ` from the type `AlgebraicClosure F`.

## Chapter08

`Fintype.card` counts field elements, including zero. For relative
Frobenius the exponent is the **base** cardinality. Taking the base to
be `ZMod p` recovers the p-th power map; degree then means dimension over
the prime field. Embeddability of one finite field into another is the
intrinsic version of inclusion in a fixed algebraic closure. The
cyclotomic Galois group uses automorphisms over ℚ, not all permutations
of the primitive roots.

## Chapter09

Linear orders on commutative rings use `IsStrictOrderedRing`. Rational
embeddings are unital ring maps. Sequences have domain `ℕ+` and convergence
means `Tendsto` at `atTop`. The ℝ completeness and Archimedean facts do
not purport to give the book's explicit quotient construction. Digits
are least significant first, no redundant leading zero, with zero represented
by the empty list; without a normalization the printed finite-list
uniqueness assertion would be false. Complex conjugation uses `conj`,
complex absolute value the norm.

## Chapter10

`A ↪ B` bundles an injection; `A ≃ B` bundles a bijection. Cardinal
comparisons involving sets view each set as a subtype. Denumerable means
**countably infinite**, represented by cardinality `ℵ₀` (not just
`Countable`). A family indexed by the positive integers is reindexed by
`ℕ` via the successor bijection. Finite subsets are `Finset`. Finite
products require a positive number of factors for the infinite cardinal
formula. All choice principles come from Mathlib, including Zorn's lemma.

## Appendix

We use the standard `ℕ`, `Nat.succ` and `ℤ`, proving the recursion
properties and their uniqueness rather than creating new arithmetic types.
The successor map into positive naturals is `Nat.succPNat`. `Fin n`
indexes the book's `Jₙ` by subtracting one; the explicit equivalence
`OneBasedInitialSegment` shifts back. Deleting an element uses
`finSuccAboveEquiv` on those indices. `ℤ` uses nonnegative naturals and
`Int.negSucc n` for the negative of `n+1`. In §3 a finite set of previous
choices represents a prefix, and `pick` acts on its complement by choosing
one element outside that finite set. The element with index `0` is the
book's first choice. The successor marks in both recurrences were checked
against the printed formulas (PDF 384 and 386).
