import Tao.Analysis2.Chapter06.InverseDerivative
import Mathlib.Topology.Instances.Matrix

/-! PDF 153. The correspondence between matrices and linear
maps respects composition and sends the identity to the unit.
It therefore identifies invertibility in the two descriptions. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Function

variable {n : ℕ} [NeZero n] {L : RowVector n → RowVector n} {A : RealMatrix n n}

theorem matrixIdentity : matrixAction (1 : RealMatrix n n) = id := by
  funext x
  ext i
  simp [p130_l03,Matrix.one_apply]

theorem matrixInverseIdentities (h : IsUnit A.det) :
    LeftInverse (matrixAction A⁻¹) (matrixAction A) ∧
      RightInverse (matrixAction A⁻¹) (matrixAction A) := by
  constructor
  · have he := lemma_6_1_16 A⁻¹ A
    rw [productBridge,Matrix.nonsing_inv_mul _ h,matrixIdentity] at he
    exact fun t => congrFun he t
  · have he := lemma_6_1_16 A A⁻¹
    rw [productBridge,Matrix.mul_nonsing_inv _ h,matrixIdentity] at he
    exact fun t => congrFun he t

theorem p153_l21 (A : RealMatrix n n) : Bijective (matrixAction A) ↔ IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro hb
    obtain ⟨B,hB,_⟩ := lemma_6_1_13 (lemma_6_7_1 (p130_l15 A) hb)
    have he : matrixAction B ∘ matrixAction A = id := by
      rw [← hB]
      exact funext (leftInverse_invFun hb.1)
    rw [lemma_6_1_16,productBridge,← matrixIdentity] at he
    exact Matrix.isUnit_det_of_left_inverse (p131_l18 _ _ he)
  · intro h
    obtain ⟨hu,hv⟩ := matrixInverseIdentities h
    exact ⟨hu.injective,hv.surjective⟩

abbrev MatrixInvertibilityCriterion := @p153_l21

theorem p153_l23 (he : L = matrixAction A) : Bijective L ↔ A.det ≠ 0 := by
  rw [he,p153_l21,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

abbrev DeterminantInvertibilityCriterion := @p153_l23

theorem inverseMatrixAction (he : L = matrixAction A) (hb : Bijective L) :
    invFun L = matrixAction A⁻¹ := by
  subst L
  have h := (p153_l21 A).mp hb
  have hr := (matrixInverseIdentities ((Matrix.isUnit_iff_isUnit_det A).mp h)).2
  exact funext fun t => hb.1 (((rightInverse_invFun hb.2) t).trans (hr t).symm)

end

end Tao.Analysis2.Chapter06
