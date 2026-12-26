import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Exercise 4.7.2, PDF 104. Isolate a zero using only the
definition of the derivative as a limit of difference quotients. -/

namespace Tao.Analysis2.Chapter04

/-- At a second zero the difference quotient vanishes. Its distance
from L is then exactly |L|, contradicting the strict error bound. -/
theorem exercise_4_7_2_general {f : ℝ → ℝ} {x L : ℝ} (derivative : HasDerivAt f L x)
    (root : f x = 0) (nonzero : L ≠ 0) :
    ∃ c > 0, ∀ y : ℝ, 0 < |x-y| → |x-y| < c → f y ≠ 0 := by
  obtain ⟨c, positive, estimate⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    derivative.tendsto_slope |L| (abs_pos.mpr nonzero)
  refine ⟨c, positive, fun y separated close secondRoot => ?_⟩
  have distinct : y ≠ x := (sub_ne_zero.mp (abs_pos.mp separated)).symm
  have distance : dist y x < c := by rwa [dist_comm, Real.dist_eq]
  have bound := estimate (show y ∈ ({x} : Set ℝ)ᶜ from distinct) distance
  rw [Real.dist_eq, slope_def_field, secondRoot, root, sub_zero, zero_div,
    zero_sub, abs_neg] at bound
  exact (lt_irrefl |L|) bound

abbrev NonzeroDerivativeIsolatesZero := @exercise_4_7_2_general

end Tao.Analysis2.Chapter04
