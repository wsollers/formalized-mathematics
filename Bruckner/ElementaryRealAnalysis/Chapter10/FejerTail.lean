import Bruckner.ElementaryRealAnalysis.Chapter10.FejerEstimates
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The extra factor of epsilon in the far-integral estimate on PDF 658
does not follow even with a cutoff satisfying the near-field estimate. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Set Real MeasureTheory

theorem p658_l24_counterexample :
    Continuous cos ∧ Function.Periodic cos (2 * π) ∧
    (∀ x : ℝ, ∀ t ∈ Icc 0 (π / 6),
      |cos (x + t) + cos (x - t) - 2 * cos x| < 2 / 5) ∧
    (FejerTailSup (π / 6) 0 * (2 / 5) / π) *
      (∫ t in (π / 6)..π, |cos (0 + t)| + |cos (0 - t)| + 2 * |cos 0|) <
    (1 / π) * ∫ t in (π / 6)..π,
      |cos (0 + t) + cos (0 - t) - 2 * cos 0| * FejerKernel 0 t := by
  have hδ : 0 < π / 6 := by positivity
  have hp : π / 6 ≤ π := by linarith [pi_pos]
  have hk (t : ℝ) : FejerKernel 0 t = 1 / 2 := by
    simp [FejerKernel, p660_l05, Chapter03.InitialArithmeticMean, Chapter03.p213_l23_mean,
      Chapter03.InclusivePrefix, Chapter03.p211_l28, DirichletKernel, p659_l09]
  have hm : FejerTailSup (π / 6) 0 = 1 / 2 := by
    obtain ⟨t, _, ht⟩ := ((p658_l23 hδ hp).1 0).1
    exact ht.symm.trans (hk t)
  refine ⟨continuous_cos, cos_periodic, ?_, ?_⟩
  · intro x t ht
    have hl := cos_le_cos_of_nonneg_of_le_pi ht.1 hp ht.2
    rw [cos_pi_div_six] at hl
    have hr : 8 / 5 < Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    rw [cos_add, cos_sub, show cos x * cos t - sin x * sin t +
      (cos x * cos t + sin x * sin t) - 2 * cos x = cos x * (2 * cos t - 2) by ring,
      abs_mul, abs_of_nonpos (show 2 * cos t - 2 ≤ 0 by linarith [cos_le_one t])]
    exact (mul_le_of_le_one_left (by linarith [cos_le_one t]) (abs_cos_le_one x)).trans_lt
      (by linarith)
  · simp only [hm, hk, zero_add, zero_sub, cos_neg, cos_zero, abs_one]
    have hi : (∫ t in (π / 6)..π, |cos t| + |cos t| + 2 * 1) ≤
        ∫ _t in (π / 6)..π, (4 : ℝ) := by
      refine intervalIntegral.integral_mono_on hp
        (((continuous_cos.abs.add continuous_cos.abs).add continuous_const).intervalIntegrable _ _)
        intervalIntegrable_const ?_
      intro t _
      linarith [abs_cos_le_one t]
    have he (t : ℝ) : |cos t + cos t - 2 * 1| * (1 / 2) = 1 - cos t := by
      rw [abs_of_nonpos (by linarith [cos_le_one t] : cos t + cos t - 2 * 1 ≤ 0)]
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_cos.intervalIntegrable _ _), integral_cos, sin_pi, sin_pi_div_six,
      intervalIntegral.integral_const, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans_lt ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [pi_pos]
    <;> linarith [pi_pos]

abbrev CosineRefutesExtraToleranceFactorInFarEstimate := p658_l24_counterexample

end Bruckner.ElementaryRealAnalysis.Chapter10
