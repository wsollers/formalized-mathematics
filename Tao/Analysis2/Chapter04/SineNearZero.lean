import Tao.Analysis2.Chapter04.TrigonometricLaws
import Tao.Analysis2.Chapter04.IsolatedZeros

/-! Exercise 4.7.2, PDF 104. The simple zero at the origin
separates all positive zeros of sine from zero. -/

namespace Tao.Analysis2.Chapter04

open Set

theorem exercise_4_7_2 : ∃ c > 0, ∀ y ∈ Ioo (0 : ℝ) c, Real.sin y ≠ 0 := by
  obtain ⟨sineZero, cosineOne⟩ := theorem_4_7_2_e
  have derivative := (theorem_4_7_2_b 0).1
  rw [cosineOne] at derivative
  obtain ⟨c, positive, isolated⟩ := exercise_4_7_2_general derivative sineZero one_ne_zero
  refine ⟨c, positive, fun y inside => ?_⟩
  have distance : |0 - y| = y := by rw [zero_sub, abs_neg, abs_of_pos inside.1]
  exact isolated y (distance.symm ▸ inside.1) (distance.symm ▸ inside.2)

abbrev FirstSineZeroSeparated := exercise_4_7_2

end Tao.Analysis2.Chapter04
