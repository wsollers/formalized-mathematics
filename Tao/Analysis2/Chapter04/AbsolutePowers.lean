import Tao.Analysis2.Chapter04.PolynomialAnalyticity
import Tao.Analysis2.Chapter04.AbsoluteCube

/-! Example 4.2.8 (PDF 83). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set

theorem example_4_2_8 :
    ¬ RealAnalyticAt univ (fun x => |x|) 0 ∧
      ∀ a : ℝ, a ≠ 0 → RealAnalyticAt univ (fun x => |x|) a := by
  constructor
  · rintro ⟨r,c,h⟩
    exact not_differentiableAt_abs_zero (h.derivative (memCentered.mpr (by simpa using h.1))).differentiableAt
  · intro a ha
    let c (n : ℕ) := if n = 0 then |a| else if 0 < a then (1:ℝ) else -1
    refine ⟨|a|,truncated 1 c,finiteExpansion (abs_pos.mpr ha) (subset_univ _) 1 ?_⟩
    intro x hx
    rcases lt_or_gt_of_ne ha with h|h
    · have hx' : x < 0 := by
        have h₁ := hx.2
        rw [abs_of_neg h] at h₁
        linarith
      simp [c,Finset.sum_range_succ,abs_of_neg h,abs_of_neg hx',not_lt.mpr h.le]
      ring
    · have hx' : 0 < x := by
        have h₁ := hx.1
        rw [abs_of_pos h] at h₁
        linarith
      simp [c,Finset.sum_range_succ,abs_of_pos h,abs_of_pos hx',h]


abbrev AbsoluteValueAnalyticAwayFromZero := example_4_2_8

end

end Tao.Analysis2.Chapter04
