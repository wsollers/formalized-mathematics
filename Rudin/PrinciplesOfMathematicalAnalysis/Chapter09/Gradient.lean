import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Partials
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module Metric
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n m k : ℕ}

local notation "vec" i:max => EuclideanSpace.single i (1:ℝ)

open scoped RealInnerProductSpace
variable {f : E n → ℝ} {x : E n} {γ : ℝ → E n} {t : ℝ} {v : E n}

theorem example_9_18 (h : DifferentiableAt ℝ f (γ t)) (d : HasDerivAt γ v t) :
    HasDerivAt (f ∘ γ) (∑ j, lineDeriv ℝ f (γ t) (vec j) * v j) t := by
  have H := h.hasFDerivAt.comp_hasDerivAt t d
  have e := congrArg (fderiv ℝ f (γ t)) (definition_9_1_standard n v)
  rw [← e, map_sum] at H
  simpa only [fun j => (h.hasFDerivAt.hasLineDerivAt (vec j)).lineDeriv, map_smul,
    smul_eq_mul, mul_comm] using H
noncomputable abbrev CurveChainRule := @example_9_18

theorem example_9_18_gradient (h : DifferentiableAt ℝ f x) (v : E n) :
    (∀ j, gradient f x j = lineDeriv ℝ f x (vec j)) ∧
    fderiv ℝ f x v = ⟪gradient f x, v⟫ := by
  have e (w : E n) : fderiv ℝ f x w = ⟪gradient f x, w⟫ := by
    rw [← toDual_gradient]
    rfl
  refine ⟨fun j => ?_, e v⟩
  rw [(h.hasFDerivAt.hasLineDerivAt _).lineDeriv, e, EuclideanSpace.inner_single_right]
  simp
noncomputable abbrev GradientFormula := @example_9_18_gradient

theorem example_9_18_direction (h : DifferentiableAt ℝ f x) (v : E n) :
    Tendsto (fun t : ℝ => (f (x + t • v) - f x) / t) (𝓝[≠] 0)
      (𝓝 ⟪gradient f x, v⟫) := by
  rw [← (example_9_18_gradient h v).2]
  simpa only [smul_eq_mul, div_eq_inv_mul] using
    hasLineDerivAt_iff_tendsto_slope_zero.mp (h.hasFDerivAt.hasLineDerivAt v)
noncomputable abbrev DirectionalLimit := @example_9_18_direction

theorem example_9_18_maximum (h : DifferentiableAt ℝ f x) (p : gradient f x ≠ 0) :
    let u := ‖gradient f x‖⁻¹ • gradient f x
    ‖u‖ = 1 ∧ ∀ v : E n, ‖v‖ = 1 → lineDeriv ℝ f x v ≤ lineDeriv ℝ f x u := by
  have q := norm_pos_iff.mpr p
  dsimp only
  constructor
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg q.le, inv_mul_cancel₀ q.ne']
  intro v hv
  simp only [fun w => (h.hasFDerivAt.hasLineDerivAt w).lineDeriv,
    fun w => (example_9_18_gradient h w).2, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [sq, inv_mul_cancel_left₀ q.ne']
  simpa [hv] using (le_trans (le_abs_self _) (abs_real_inner_le_norm (gradient f x) v))
noncomputable abbrev MaximalDirection := @example_9_18_maximum

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
