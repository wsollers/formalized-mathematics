import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.NoncommRing

noncomputable section

namespace Lang.UndergraduateAlgebra.Chapter06

variable {K : Type*} [Field K] {n : Type*} [DecidableEq n] [Fintype n]

abbrev p244_l11 (n : Type*) [DecidableEq n] [Fintype n] (K : Type*) [Field K] :=
  Matrix.GeneralLinearGroup n K
abbrev GeneralLinearGroup := @p244_l11

theorem p244_l21 (A : Matrix n n K) : IsUnit A ↔ A.det ≠ 0 :=
  A.isUnit_iff_isUnit_det.trans isUnit_iff_ne_zero
abbrev InvertibleByDeterminant := @p244_l21

theorem exercise_1_3 (A B : Matrix.GeneralLinearGroup n K) : orderOf A = orderOf (B * A * B⁻¹) :=
  ((MulAut.conj B).orderOf_eq A).symm
abbrev ConjugationOrder := @exercise_1_3

theorem exercise_1_4_a {V : Type*} [AddCommGroup V] [Module K V] {A : Module.End K V} {v : V} {a : K}
    (hv : A.HasEigenvector a v) (m : ℕ) : (A ^ m).HasEigenvector (a ^ m) v :=
  ⟨Module.End.mem_eigenspace_iff.mpr (hv.pow_apply m), hv.2⟩
abbrev PowerEigenvalue := @exercise_1_4_a

theorem exercise_1_4_b {V : Type*} [AddCommGroup V] [Module K V] {A : Module.End K V} {a : K}
    (ha : A.HasEigenvalue a) {m : ℕ} (hm : 0 < m) (h : A ^ m = 1) :
    ∃ k : ℕ, 0 < k ∧ a ^ k = 1 := by
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  refine ⟨m, hm, smul_left_injective K hv.2 ?_⟩
  change a ^ m • v = (1 : K) • v
  rw [← hv.pow_apply m, h, Module.End.one_apply, one_smul]
abbrev FiniteOrderEigenvalue := @exercise_1_4_b

theorem exercise_1_7 {A : Matrix n n K} (h : IsNilpotent A) : IsUnit (1 + A) := h.isUnit_one_add
abbrev NilpotentMatrixUnit := @exercise_1_7

theorem p247_l53_product (K : Type*) [Field K] [Fintype K] (m : ℕ) :
    Nat.card (Matrix.GeneralLinearGroup (Fin m) K) =
      ∏ i : Fin m, (Fintype.card K ^ m - Fintype.card K ^ (i : ℕ)) := Matrix.card_GL_field m
abbrev GeneralLinearOrder := @p247_l53_product

theorem p248_l08 (A : Matrix (Fin 2) (Fin 2) K) : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 :=
  Matrix.det_fin_two A
abbrev TwoByTwoDeterminant := @p248_l08

theorem p248_l12 (A B : Matrix n n K) : (A * B).det = A.det * B.det := Matrix.det_mul A B
abbrev DeterminantMultiplicative := @p248_l12

theorem p248_l16 (A : Matrix (Fin 2) (Fin 2) K) : IsUnit A ↔ A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by
  rw [p244_l21, p248_l08]
abbrev TwoByTwoInvertibility := @p248_l16

abbrev p248_l27 (n : Type*) [DecidableEq n] [Fintype n] (K : Type*) [Field K] :
    Matrix.GeneralLinearGroup n K →* Kˣ := Matrix.GeneralLinearGroup.det
abbrev DeterminantHomomorphism := @p248_l27

abbrev p251_l27 (n : Type*) [DecidableEq n] [Fintype n] (K : Type*) [Field K] := (p248_l27 n K).ker
abbrev SpecialLinearSubgroup := @p251_l27

theorem p251_l29 (A : Matrix.GeneralLinearGroup n K) :
    (A ∈ p251_l27 n K ↔ A.val.det = 1) ∧ (p251_l27 n K).Normal :=
  ⟨⟨fun h => congrArg Units.val (show p248_l27 n K A = 1 from h),
    fun h => show p248_l27 n K A = 1 from Units.ext h⟩, inferInstance⟩
abbrev SpecialLinearNormal := @p251_l29

abbrev p268_l04 (X Y : Matrix n n K) := X * Y - Y * X
abbrev MatrixCommutator := @p268_l04

theorem p268_l17 (X Y Z : Matrix n n K) :
    p268_l04 X (p268_l04 Y Z) = p268_l04 (p268_l04 X Y) Z + p268_l04 Y (p268_l04 X Z) := by
  unfold p268_l04
  noncomm_ring
abbrev CommutatorDerivation := @p268_l17

theorem p254_l17 (G : Type*) [Group G] : (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆).Normal := inferInstance
abbrev DerivedSubgroupNormal := @p254_l17

end Lang.UndergraduateAlgebra.Chapter06
