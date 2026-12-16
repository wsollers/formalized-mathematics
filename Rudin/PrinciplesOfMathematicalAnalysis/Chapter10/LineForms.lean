import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Forms
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {γ : ℝ → R n} {a b : ℝ}

theorem helper_line_jacobian (I : Fin 1 → Fin n) (u : R 1)
    (h : DifferentiableAt ℝ (fun t => γ t (I 0)) (u 0)) :
    definition_10_11_jacobian I (fun x => γ (x 0)) u =
      deriv (fun t => γ t (I 0)) (u 0) := by
  let p : (R 1) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let i : ℝ →L[ℝ] (R 1) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  let g := fun t => γ t (I 0)
  have d : HasFDerivAt (fun (v : R 1) (j : Fin 1) => γ (v 0) (I j))
      (i.comp ((fderiv ℝ g (u 0)).comp p)) u := by
    have e : (fun v : R 1 => fun j => γ (v 0) (I j)) = i ∘ g ∘ p := by
      funext v j; rw [Subsingleton.elim j 0]; rfl
    rw [e]
    exact i.hasFDerivAt.comp u (h.hasFDerivAt.comp u p.hasFDerivAt)
  rw [definition_10_11_jacobian,d.fderiv]
  change LinearMap.det (i.comp ((fderiv ℝ g (u 0)).comp p)).toLinearMap = _
  rw [← LinearMap.det_toMatrix',Matrix.det_fin_one,LinearMap.toMatrix'_apply]
  change fderiv ℝ g (u 0) ((Pi.single (0 : Fin 1) (1:ℝ) : R 1) 0) = _
  rw [Pi.single_eq_same]
  rfl
noncomputable abbrev LineCoordinateDerivative := @helper_line_jacobian

theorem definition_10_11_line (A : (Fin 1 → Fin n) → (R n) → ℝ)
    (ab : a ≤ b) (h : ∀ t ∈ Icc a b, ∀ j, DifferentiableAt ℝ (fun u => γ u j) t) :
    definition_10_11_integral A ((fun u : R 1 => u 0) ⁻¹' Icc a b) (fun u => γ (u 0)) =
    ∫ t in a..b, ∑ j, A (fun _ => j) (γ t) * deriv (fun u => γ u j) t := by
  rw [intervalIntegral.integral_of_le ab,← integral_Icc_eq_integral_Ioc]
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  rw [← (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb e.measurableEmbedding]
  refine setIntegral_congr_fun (measurableSet_Icc.preimage e.measurable) ?_
  intro u hu
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n))
  intro I
  change A I (γ (u 0)) * _ = A (fun _ => I 0) (γ (u 0)) * _
  rw [helper_line_jacobian I u (h _ hu _)]
  have s : (fun _ : Fin 1 => I 0) = I := funext fun j => congrArg I (Subsingleton.elim 0 j)
  rw [s]
  rfl
noncomputable abbrev LineFormEvaluation := @definition_10_11_line

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
