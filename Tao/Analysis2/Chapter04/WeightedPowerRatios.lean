import Tao.Analysis2.Chapter04.ConvergenceThreshold

/-! Example 4.1.7 (PDF 81). The coefficient of degree zero vanishes.
Start the ratio test with the term of degree one. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology

def indexTail (x : ℝ) (i : ℕ) := terms 1 (fun n => n) x (1+i)

theorem indexTailFormula (x : ℝ) (i : ℕ) :
    indexTail x i = ((i:ℝ)+1) * (x-1)^(i+1) := by
  simp [indexTail, terms, PowerTerm, definition_4_1_1, Nat.add_comm 1 i]

theorem indexTailNonzero {x : ℝ} (hx : x ≠ 1) (i : ℕ) : indexTail x i ≠ 0 := by
  rw [indexTailFormula]
  exact mul_ne_zero (by positivity) (pow_ne_zero _ (sub_ne_zero.mpr hx))

def absoluteRatios (u : ℕ → ℝ) (i : ℕ) := |u (i+1)| / |u i|

theorem example_4_1_7_ratio {x : ℝ} (hx : x ≠ 1) :
    Tendsto (absoluteRatios (indexTail x)) atTop (𝓝 |x-1|) := by
  have reciprocal := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have limit := (reciprocal.const_add 1).mul_const |x-1|
  rw [add_zero, one_mul] at limit
  apply limit.congr'
  filter_upwards with i
  have distance : 0 < |x-1| := abs_pos.mpr (sub_ne_zero.mpr hx)
  rw [absoluteRatios, indexTailFormula, indexTailFormula, abs_mul, abs_mul,
    abs_pow, abs_pow, abs_of_pos (by positivity : 0 < ((i+1:ℕ):ℝ)+1),
    abs_of_pos (by positivity : 0 < (i:ℝ)+1), pow_succ _ (i+1), Nat.cast_succ]
  field_simp

abbrev RatioOfWeightedPowers := @example_4_1_7_ratio

end

end Tao.Analysis2.Chapter04
