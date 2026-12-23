import Tao.Analysis2.Chapter03.ClosedGeometricSeries
import Tao.Analysis1.Chapter10.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Example 3.7.4, Exercise 4.7.10(a) and the estimate in the hint (PDF 71, 105–106). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set Tao.Analysis1.Chapter10

def cosineTerm (n : ℕ) (x : ℝ) := (1/4 : ℝ)^n * Real.cos (32^n * Real.pi * x)

theorem cosineBound (n : ℕ) (x : ℝ) : |cosineTerm n x| ≤ (1/4 : ℝ)^n := by
  rw [cosineTerm,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/4 : ℝ)^n)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

theorem cosineNorm (n : ℕ) : SupNorm (cosineTerm n) = (1/4 : ℝ)^n := by
  have h := boundedByConstant (by positivity) (cosineBound n)
  refine le_antisymm (supNormLe (by positivity) (cosineBound n)) ?_
  have ht := absLeSupNorm h 0
  rw [cosineTerm,mul_zero,Real.cos_zero,mul_one,abs_of_nonneg (by positivity)] at ht
  exact ht

theorem cosineSeriesExists :
    ∃ f, UniformSeries cosineTerm f ∧ ContinuousIn RealDistance RealDistance f := by
  apply theorem_3_5_7 example_1_1_4
  · exact fun n _ => boundedByConstant (by positivity) (cosineBound n)
  · intro n _
    apply continuousBridge.mpr
    unfold cosineTerm
    fun_prop
  · rw [show normTerms cosineTerm = fun i => (1/4 : ℝ)^(i+1) from funext fun i => cosineNorm _]
    exact (p066_l27 (by norm_num) (by norm_num)).2

def p071_l38 := cosineSeriesExists.choose
abbrev WeierstrassFunction := p071_l38

theorem exercise_4_7_10_a :
    UniformSeries cosineTerm WeierstrassFunction ∧
    ContinuousIn RealDistance RealDistance WeierstrassFunction :=
  cosineSeriesExists.choose_spec

abbrev ContinuousCosineSeries := exercise_4_7_10_a

theorem p106_l24 (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x-y| := by
  have hc : DomainDifferentiable univ Real.cos :=
    fun t _ _ => ⟨_,wholeD.mpr (Real.hasDerivAt_cos t)⟩
  have hb : ∀ z L, HasSlope univ Real.cos z L → |L| ≤ 1 := by
    intro z L hz
    rw [(wholeD.mp hz).unique (Real.hasDerivAt_cos z),abs_neg]
    exact Real.abs_sin_le_one _
  have h := exercise_10_2_7_hint hc zero_lt_one hb
  have ht : |Real.cos x - Real.cos y| ≤ 1 * |x-y| := h.dist_le_mul x y
  rwa [one_mul] at ht

abbrev CosineBoundByMeanValue := p106_l24

theorem cosineTermDifference (n : ℕ) (x y : ℝ) :
    |cosineTerm n x - cosineTerm n y| ≤ 8^n * Real.pi * |x-y| := by
  rw [cosineTerm,cosineTerm,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/4 : ℝ)^n)]
  apply (mul_le_mul_of_nonneg_left (p106_l24 _ _) (by positivity : 0 ≤ (1/4 : ℝ)^n)).trans
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (32 : ℝ)^n * Real.pi)]
  rw [← mul_assoc,← mul_assoc,← mul_pow]
  norm_num

theorem earlyCosines (k : ℕ) (x y : ℝ) :
    |FunctionSum cosineTerm k x - FunctionSum cosineTerm k y| ≤
    ((8 : ℝ)^(k+1) - 8)/7 * Real.pi * |x-y| := by
  induction k with
  | zero => simp [FunctionSum,p065_l12]
  | succ k ih =>
    rw [functionSumSucc]
    change |FunctionSum cosineTerm k x + cosineTerm (k+1) x -
      (FunctionSum cosineTerm k y + cosineTerm (k+1) y)| ≤ _
    rw [add_sub_add_comm]
    apply (abs_add_le ..).trans
    apply (add_le_add ih (cosineTermDifference (k+1) x y)).trans
    rw [pow_succ _ (k+1)]
    exact le_of_eq (by ring)

end

end Tao.Analysis2.Chapter03
