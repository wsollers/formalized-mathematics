import Tao.Analysis2.Chapter04.ExponentialSeries
import Tao.Analysis2.Chapter04.ExponentialAddition
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Theorem 4.5.2(f) and Exercise 4.5.1, PDF 92–94. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Tao.Analysis1.Chapter07 Tao.Analysis1.Chapter08

theorem seriesExpStrictMono : StrictMono seriesExp := by
  intro x y h
  have h' := mul_lt_mul_of_pos_left (exercise_4_5_1_positive (sub_pos.mpr h))
    (seriesExpPositive x)
  rwa [mul_one,← theorem_4_5_2_d,show x+(y-x)=y by ring] at h'

theorem theorem_4_5_2_f (x y : ℝ) : seriesExp x < seriesExp y ↔ x < y :=
  seriesExpStrictMono.lt_iff_lt

abbrev ExponentialOrderEquivalence := theorem_4_5_2_f

theorem seriesExpBridge : seriesExp = Real.exp := by
  funext x
  rw [Real.exp_eq_exp_ℝ]
  exact remark_7_2_3 (exponentialSum x) (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat

abbrev exercise_4_5_1 :=
  And.intro theorem_4_5_2_a (And.intro theorem_4_5_2_b (And.intro theorem_4_5_2_c
    (And.intro theorem_4_5_2_d (And.intro theorem_4_5_2_e theorem_4_5_2_f))))

abbrev VerifyExponentialLaws := exercise_4_5_1

end

end Tao.Analysis2.Chapter04
