import Tao.Analysis2.Chapter06.InvertibleJacobian
import Tao.Analysis2.Chapter06.DerivativeField

/-! Exercise 6.7.4 (PDF 153). Use the nonvanishing determinant
to select the smaller source neighborhood. Each matrix column
depends continuously on the point. Continuity of matrix inversion
at nonsingular matrices gives continuity of the inverse linear
maps applied to any fixed vector. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Function

variable {n : ℕ} [NeZero n] {E : Set (RowVector n)} {f : RowVector n → RowVector n}
variable {A : RowVector n → RowVector n → RowVector n}

theorem DerivativeField.continuousMatrix (h : DerivativeField E f A) :
    ContinuousOn (fun x => imageColumns (A x)) E := by
  rw [continuousOn_iff_continuous_restrict]
  apply continuous_matrix
  intro i j
  have hc := continuousOn_iff_continuous_restrict.mp (h.continuous (basisRow j))
  exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp hc

theorem p153_l43 (h : DerivativeField E f A) :
    IsOpen {x | x ∈ E ∧ Bijective (A x)} := by
  have hc : ContinuousOn (fun x => (imageColumns (A x)).det) E :=
    continuous_id.matrix_det.comp_continuousOn h.continuousMatrix
  have he : {x | x ∈ E ∧ Bijective (A x)} =
      E ∩ (fun x => (imageColumns (A x)).det) ⁻¹' ({0}ᶜ : Set ℝ) := by
    ext x
    exact and_congr_right fun hx => p153_l23 (p131_l16 (h.derivative _ hx).2.2.1)
  rw [he]
  exact hc.isOpen_inter_preimage h.domain isOpen_compl_singleton

abbrev NonsingularPointsOpen := @p153_l43

theorem matrixEvaluationContinuous (v : RowVector n) :
    Continuous (fun B : RealMatrix n n => matrixAction B v) := by
  apply rowContinuous
  intro i
  simp_rw [p130_l03]
  exact continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).mul continuous_const

theorem p153_l45 (h : DerivativeField E f A) (hb : ∀ x ∈ E, Bijective (A x)) (v : RowVector n) :
    ContinuousOn (fun x => invFun (A x) v) E := by
  have hi : ContinuousOn (fun x => (imageColumns (A x))⁻¹) E := by
    intro x hx
    have hn := (p153_l23 (p131_l16 (h.derivative x hx).2.2.1)).mp (hb x hx)
    have hu := continuousAt_matrix_inv (imageColumns (A x))
      (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hn)
    exact hu.comp_continuousWithinAt_of_eq (h.continuousMatrix x hx) rfl
  apply ((matrixEvaluationContinuous v).comp_continuousOn hi).congr
  intro x hx
  exact congrFun (inverseMatrixAction (p131_l16 (h.derivative x hx).2.2.1) (hb x hx)) v

abbrev InverseLinearMapsContinuous := @p153_l45

end

end Tao.Analysis2.Chapter06
