import Mathlib.FieldTheory.Tower
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open scoped IntermediateField
variable (K E F : Type*) [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F]
namespace Aluffi.AlgebraChapter0.Chapter07

theorem lemma_7_1_9 [FiniteDimensional K F] (x : F) :
    IsAlgebraic K x ∧ (minpoly K x).natDegree ≤ Module.finrank K F :=
  ⟨Algebra.IsAlgebraic.isAlgebraic x, minpoly.natDegree_le x⟩
abbrev AlgebraicDegreeBound := @lemma_7_1_9

theorem proposition_7_1_10 [Algebra E F] [IsScalarTower K E F] :
    (FiniteDimensional K F ↔ FiniteDimensional K E ∧ FiniteDimensional E F) ∧
    (FiniteDimensional K F → Module.finrank K F = Module.finrank E F * Module.finrank K E) := by
  constructor
  · constructor
    · intro h
      exact ⟨FiniteDimensional.left K E F, FiniteDimensional.right K E F⟩
    · rintro ⟨h₁, h₂⟩
      exact FiniteDimensional.trans K E F
  · intro _
    exact (Module.finrank_mul_finrank K E F).symm.trans (Nat.mul_comm _ _)
abbrev TowerDegree := @proposition_7_1_10

theorem corollary_7_1_11 [Algebra E F] [IsScalarTower K E F] [FiniteDimensional K F] :
    Module.finrank K E ∣ Module.finrank K F ∧ Module.finrank E F ∣ Module.finrank K F := by
  rw [← Module.finrank_mul_finrank K E F]
  exact ⟨dvd_mul_right _ _, dvd_mul_left _ _⟩
abbrev IntermediateDegreeDivisibility := @corollary_7_1_11

theorem theorem_7_2_3 : IsAlgClosure K (AlgebraicClosure K) ∧
    (IsAlgClosure K E → IsAlgClosure K F → Nonempty (E ≃ₐ[K] F)) := by
  refine ⟨inferInstance, ?_⟩
  intro e f
  exact ⟨IsAlgClosure.equiv K E F⟩
abbrev ClosureAndUniqueness := @theorem_7_2_3

theorem theorem_7_2_9 [Algebra.FiniteType K F] : FiniteDimensional K F ∧ Algebra.IsAlgebraic K F := by
  letI : Module.Finite K F := finite_of_finite_type_of_isJacobsonRing K F
  exact ⟨inferInstance, inferInstance⟩
abbrev FiniteTypeField := @theorem_7_2_9

theorem proposition_7_5_18 [h : Algebra.IsAlgebraic K F] :
    (∃ x : F, K⟮x⟯ = ⊤) ↔ Finite (IntermediateField K F) := by
  have e := Field.exists_primitive_element_iff_finite_intermediateField K F
  exact ⟨fun hx => e.mp ⟨h, hx⟩, fun hf => (e.mpr hf).2⟩
abbrev SimpleExtensionCriterion := @proposition_7_5_18

theorem proposition_7_5_19 [FiniteDimensional K F] [Algebra.IsSeparable K F] : ∃ x : F, K⟮x⟯ = ⊤ :=
  Field.exists_primitive_element K F
abbrev PrimitiveElement := @proposition_7_5_19

theorem p480_l31 [FiniteDimensional K F] :
    (Algebra.IsSeparable K F ∧ Normal K F) ↔ Nat.card (F ≃ₐ[K] F) = Module.finrank K F := by
  rw [← isGalois_iff]
  exact ⟨fun _ => IsGalois.card_aut_eq_finrank K F, IsGalois.of_card_aut_eq_finrank K F⟩
abbrev GaloisAutomorphismCount := @p480_l31

theorem theorem_7_6_12 [FiniteDimensional K F] [IsGalois K F] :
    ∃ e : IntermediateField K F ≃o (Subgroup (F ≃ₐ[K] F))ᵒᵈ,
      ∀ L, OrderDual.ofDual (e L) = L.fixingSubgroup :=
  ⟨IsGalois.intermediateFieldEquivSubgroup, fun _ => rfl⟩
abbrev GaloisCorrespondence := @theorem_7_6_12

theorem theorem_7_7_1 : IsAlgClosed ℂ := Complex.isAlgClosed
abbrev ComplexFieldClosed := @theorem_7_7_1

end Aluffi.AlgebraChapter0.Chapter07
