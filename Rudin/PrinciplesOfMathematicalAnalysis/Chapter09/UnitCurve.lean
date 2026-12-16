import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module Metric
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n m k : ℕ}

open scoped RealInnerProductSpace

theorem exercise_9_13 {f : ℝ → E 3} (hd : Differentiable ℝ f)
    (h : ∀ t, ‖f t‖ = 1) (t : ℝ) : ⟪deriv f t, f t⟫ = 0 := by
  have H := (hd t).hasDerivAt.norm_sq
  simp only [h, one_pow] at H
  have e := H.unique (hasDerivAt_const t (1:ℝ))
  rw [real_inner_comm]
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)
noncomputable abbrev UnitCurveOrthogonal := @exercise_9_13

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
