import Mathlib.Analysis.Normed.Module.Basic

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter11
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Normalized field value away from zero. -/
def p461_l02 (x : V) := ‖x‖⁻¹ • x
abbrev Direction := @p461_l02

/-- The direction of a nonzero field value lies on the unit sphere. -/
theorem p461_l03 {x : V} (h : x ≠ 0) : ‖Direction x‖ = 1 := by
  change ‖‖x‖⁻¹ • x‖ = 1
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
abbrev UnitDirection := @p461_l03

/-- Sum of the local indices over a finite zero set. -/
def p462_l26 {M : Type*} (s : Finset M) (index : M → ℤ) := ∑ p ∈ s, index p
abbrev TotalIndex := @p462_l26

end Spivak.DifferentialGeometry1.Chapter11
