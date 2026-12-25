import Tao.Analysis2.Chapter04.FormalPowerSeries
import Tao.Analysis2.Chapter04.RootTestDivergence

/-! Theorem 4.1.6(b) and Exercise 4.1.1(b) (PDF 80–81). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology Set Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07
open scoped ENNReal

variable {a x r : ℝ} {c : ℕ → ℝ}

theorem theorem_4_1_6_b (h : ENNReal.ofReal |x-a| < Radius c) :
    Absolute (terms a c x) := by
  by_cases hx : x = a
  · subst x
    exact (p079_l25 a c).2
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨u,h₁,h₂⟩ := EReal.exists_between_coe_real ((insideRadiusIff hp).mp h)
  apply (theorem_7_5_1_a 0 _ ?_).1
  have hv : u * |x-a| < 1 := (lt_div_iff₀ hp).mp (by simpa [one_div] using EReal.coe_lt_coe_iff.mp h₂)
  obtain ⟨N,hN⟩ := (EventualOuterBounds _).1 _ h₁
  apply lt_of_le_of_lt ((aboveInf _ N).trans (upperBound ?_))
    (show ((u*|x-a|:ℝ):EReal) < 1 from EReal.coe_lt_coe_iff.mpr hv)
  intro i hi
  apply EReal.coe_le_coe_iff.mpr
  rw [termRoot]
  exact mul_le_mul_of_nonneg_right (EReal.coe_lt_coe_iff.mp (hN i hi)).le hp.le

abbrev AbsolutelyConvergesInsideRadius := @theorem_4_1_6_b
abbrev exercise_4_1_1_b := @theorem_4_1_6_b
abbrev RootTestInsideRadius := @exercise_4_1_1_b

end

end Tao.Analysis2.Chapter04
