import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

namespace Lang.UndergraduateAlgebra.Chapter07

open Module Polynomial IntermediateField
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

abbrev p270_l05 (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E] (x : E) := IsAlgebraic F x
abbrev AlgebraicElement := @p270_l05

abbrev p270_l19 (F E : Type*) [Field F] [Field E] [Algebra F E] := FiniteDimensional F E
abbrev FiniteExtension := @p270_l19

theorem theorem_1_1 (F : Type*) [Field F] [Algebra F E] [FiniteDimensional F E] (x : E) :
    IsAlgebraic F x := (IsIntegral.of_finite F x).isAlgebraic
abbrev FiniteImpliesAlgebraic := @theorem_1_1

theorem proposition_1_2 {x : E} (hx : IsAlgebraic F x) :
    (minpoly F x).Monic ∧ Irreducible (minpoly F x) ∧
      ∀ p : F[X], minpoly F x ∣ p ↔ aeval x p = 0 :=
  ⟨minpoly.monic hx.isIntegral, minpoly.irreducible hx.isIntegral, fun _ => minpoly.dvd_iff⟩
abbrev MinimalPolynomialGenerator := @proposition_1_2

abbrev p271_l16 (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E] (x : E) :=
  (minpoly F x).natDegree
abbrev ElementDegree := @p271_l16

theorem theorem_1_3 {x : E} (hx : IsAlgebraic F x) :
    (∃ b : PowerBasis F (IntermediateField.adjoin F ({x} : Set E)), (b.gen : E) = x) ∧
    finrank F (IntermediateField.adjoin F ({x} : Set E)) = (minpoly F x).natDegree :=
  ⟨⟨IntermediateField.adjoin.powerBasis hx.isIntegral, rfl⟩,
    IntermediateField.adjoin.finrank hx.isIntegral⟩
abbrev PowerBasisDegree := @theorem_1_3

theorem theorem_1_4 (F L E : Type*) [Field F] [Field L] [Field E] [Algebra F L] [Algebra L E]
    [Algebra F E] [IsScalarTower F L E] [FiniteDimensional F L] [FiniteDimensional L E] :
    FiniteDimensional F E ∧ finrank F E = finrank L E * finrank F L :=
  ⟨FiniteDimensional.trans F L E, (finrank_mul_finrank F L E).symm.trans (Nat.mul_comm _ _)⟩
abbrev TowerLaw := @theorem_1_4

theorem exercise_1_16 : ∃ A : IntermediateField ℚ ℂ, ∀ x : ℂ, x ∈ A ↔ IsAlgebraic ℚ x :=
  ⟨algebraicClosure ℚ ℂ, fun _ => mem_algebraicClosure_iff⟩
abbrev AlgebraicNumbersFormAField := @exercise_1_16

theorem theorem_2_3 (F E L : Type*) [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L]
    [FiniteDimensional F E] [IsAlgClosed L] : Nonempty (E →ₐ[F] L) := ⟨IsAlgClosed.lift⟩
abbrev ExtensionOfEmbedding := @theorem_2_3

theorem corollary_2_4 (F E L : Type*) [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] [IsAlgClosed L] :
    Fintype.card (E →ₐ[F] L) = finrank F E := AlgHom.card F E L
abbrev EmbeddingCount := @corollary_2_4

theorem theorem_2_5 (F E : Type*) [Field F] [Field E] [Algebra F E] [CharZero F] [FiniteDimensional F E] :
    ∃ x : E, IntermediateField.adjoin F ({x} : Set E) = ⊤ := Field.exists_primitive_element F E
abbrev PrimitiveElement := @theorem_2_5

theorem theorem_3_1 (p : F[X]) : IsSplittingField F p.SplittingField p := inferInstance
abbrev SplittingFieldExists := @theorem_3_1

theorem theorem_3_2 (p : F[X]) (K L : Type*) [Field K] [Field L] [Algebra F K] [Algebra F L]
    [IsSplittingField F K p] [IsSplittingField F L p] : Nonempty (K ≃ₐ[F] L) :=
  ⟨(IsSplittingField.algEquiv K p).trans (IsSplittingField.algEquiv L p).symm⟩
abbrev SplittingFieldUniqueness := @theorem_3_2

theorem theorem_4_1 (F E : Type*) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] :
    fixedField (⊤ : Subgroup (E ≃ₐ[F] E)) = ⊥ := IsGalois.fixedField_top
abbrev FixedFieldOfFullGroup := @theorem_4_1

theorem theorem_4_2 [FiniteDimensional F E] [IsGalois F E] (K : IntermediateField F E)
    (H : Subgroup (E ≃ₐ[F] E)) : IsGalois K E ∧ fixedField (fixingSubgroup K) = K ∧
    fixingSubgroup (fixedField H) = H :=
  ⟨inferInstance, IsGalois.fixedField_fixingSubgroup K, fixingSubgroup_fixedField H⟩
abbrev GaloisCorrespondence := @theorem_4_2

theorem p298_l38_degree [FiniteDimensional F E] (H : Subgroup (E ≃ₐ[F] E)) :
    finrank (fixedField H) E = Nat.card H := finrank_fixedField_eq_card H
abbrev FixedFieldDegree := @p298_l38_degree

theorem theorem_4_10 : IsAlgClosed ℂ := inferInstance
abbrev ComplexAlgebraicClosure := @theorem_4_10

theorem theorem_7_4 (F : Type*) [Field F] : IsAlgClosure F (AlgebraicClosure F) := inferInstance
abbrev AlgebraicClosureExists := @theorem_7_4

theorem theorem_7_5 (F K L : Type*) [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
    [IsAlgClosure F K] [IsAlgClosure F L] : Nonempty (K ≃ₐ[F] L) := ⟨IsAlgClosure.equiv F K L⟩
abbrev AlgebraicClosureUniqueness := @theorem_7_5

end Lang.UndergraduateAlgebra.Chapter07
