import Mathlib.Data.Real.Basic
import Mathlib.Dynamics.FixedPoints.Defs

namespace Zoerich.MathematicalAnalysis1.AppendixB
noncomputable section

-- B.1. Nonvanishing is needed at the candidate, not on all of ℝ.
theorem p587_l05 (f α : ℝ → ℝ) (x : ℝ) (h : α x ≠ 0) :
    f x = 0 ↔ α x * f x = 0 :=
  (mul_eq_zero_iff_left h).symm
abbrev RescalingPreservesRoots := @p587_l05

def p587_l07 (f α : ℝ → ℝ) (x : ℝ) := x - α x * f x
abbrev ResidualStep := @p587_l07

theorem p587_l09 (f α : ℝ → ℝ) (x : ℝ) (h : α x ≠ 0) :
    f x = 0 ↔ Function.IsFixedPt (ResidualStep f α) x := by
  rw [p587_l05 f α x h]
  simp only [Function.IsFixedPt, ResidualStep, p587_l07, sub_eq_self]
abbrev RootIffResidualFixedPoint := @p587_l09

end
end Zoerich.MathematicalAnalysis1.AppendixB
