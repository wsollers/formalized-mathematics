import Tao.Analysis2.Chapter04.ExponentialSeries
import Tao.Analysis2.Chapter04.ExponentialAddition
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Exercise 4.5.1 and comparison with the library exponential. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Tao.Analysis1.Chapter07 Tao.Analysis1.Chapter08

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
