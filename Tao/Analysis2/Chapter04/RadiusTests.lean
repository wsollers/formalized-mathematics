import Tao.Analysis2.Chapter04.FormalPowerSeries

/-! Theorem 4.1.6(a)–(b), and Exercise 4.1.1 (PDF 80–81). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology Set Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07
open scoped ENNReal

variable {a x r : ℝ} {c : ℕ → ℝ}

theorem insideRadiusIff (hr : 0 < r) :
    ENNReal.ofReal r < Radius c ↔ UpperLimit (LabelledRoots 0 c) < ((r⁻¹:ℝ):EReal) := by
  rw [← inv_inv (Radius c), (remark_4_1_4 c).2.2, ENNReal.lt_inv_iff_lt_inv,← ENNReal.ofReal_inv_of_pos hr,
    ← EReal.coe_ennreal_lt_coe_ennreal_iff,EReal.coe_toENNReal (remark_4_1_4 c).2.1,
    EReal.coe_ennreal_ofReal]
  simp [max_eq_left (inv_nonneg.mpr hr.le)]

theorem outsideRadiusIff (hr : 0 < r) :
    Radius c < ENNReal.ofReal r ↔ ((r⁻¹:ℝ):EReal) < UpperLimit (LabelledRoots 0 c) := by
  rw [← inv_inv (Radius c), (remark_4_1_4 c).2.2, ENNReal.inv_lt_iff_inv_lt,← ENNReal.ofReal_inv_of_pos hr,
    ← EReal.coe_ennreal_lt_coe_ennreal_iff,EReal.coe_toENNReal (remark_4_1_4 c).2.1,
    EReal.coe_ennreal_ofReal]
  simp [max_eq_left (inv_nonneg.mpr hr.le)]

theorem theorem_4_1_6_a (h : Radius c < ENNReal.ofReal |x-a|) :
    SeriesDiverges (terms a c x) := by
  have hp := ENNReal.ofReal_pos.mp (bot_le.trans_lt h)
  obtain ⟨u,h₁,h₂⟩ := EReal.exists_between_coe_real ((outsideRadiusIff hp).mp h)
  apply (theorem_7_5_1_b 0 _ ?_).1
  have hv : 1 < u * |x-a| := by
    simpa [one_div] using (div_lt_iff₀ hp).mp
      (show 1 / |x-a| < u by simpa [one_div] using EReal.coe_lt_coe_iff.mp h₁)
  apply lt_of_lt_of_le (show (1:EReal) < ((u*|x-a|:ℝ):EReal) from EReal.coe_lt_coe_iff.mpr hv)
  apply le_iInf
  intro N
  obtain ⟨i,hi,hs⟩ := (RepeatedCrossings _).1 _ h₂ N
  apply le_trans _ (tailUpper hi)
  apply EReal.coe_le_coe_iff.mpr
  rw [termRoot]
  exact mul_le_mul_of_nonneg_right (EReal.coe_lt_coe_iff.mp hs).le hp.le

abbrev DivergesOutsideRadius := @theorem_4_1_6_a
abbrev exercise_4_1_1_a := @theorem_4_1_6_a
abbrev RootTestOutsideRadius := @exercise_4_1_1_a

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
