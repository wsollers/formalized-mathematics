import Tao.Analysis2.Chapter05.DifferentiableFourierSeries
import Tao.Analysis2.Chapter05.ContinuousFourierDerivative
import Tao.Analysis2.Chapter05.PlancherelTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.PSeries

/-! Exercise 5.5.4 (PDF 123–124) and Remark 5.5.2 (PDF 121).
Integration by parts identifies derivative coefficients. Plancherel
for the derivative and the reciprocal square series then provide
absolute summability for the original function. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter03 Chapter04 Complex Filter

variable {f g : ℝ → ℂ}

theorem transformIntegral (hc : Continuous f) (n : ℤ) :
    FourierTransform f n = ∫ t in (0:ℝ)..1, f t * character (-n) t := by
  rw [extendedCoefficientIntegral,complexIntegralBridge zero_le_one
    (show Continuous (fun t => f t * character (-n) t) from hc.mul (p113_l29 _).2)]

private theorem extendedDerivativeCoefficient (hf : ContinuousPeriodic f)
    (hd : ∀ x, HasDerivAt f (g x) x) (hc : Continuous g) (n : ℤ) :
    FourierTransform g n = angularFactor n * FourierTransform f n := by
  obtain ⟨periodic, coefficients⟩ := exercise_5_5_4 hf hd hc
  have formula := coefficients n
  simp only [← fourierTransformExtension] at formula
  exact formula

theorem derivativeCoefficientBound (hf : ContinuousPeriodic f)
    (hd : ∀ x, HasDerivAt f (g x) x) (hc : Continuous g) {n : ℤ} (hn : n ≠ 0) :
    ‖FourierTransform f n‖ ≤ ‖FourierTransform g n‖^2 + 1 / (n:ℝ)^2 := by
  have h₁ : 0 < |(n:ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have hm : ‖FourierTransform f n‖ ≤ ‖FourierTransform g n‖ * (1 / |(n:ℝ)|) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ h₁,extendedDerivativeCoefficient hf hd hc n,
      angularFactor,norm_mul,norm_mul,norm_I,one_mul,norm_mul,norm_mul,norm_ofNat,norm_real,
      Real.norm_eq_abs,abs_of_pos p104_l06.1,norm_real,Real.norm_eq_abs]
    rw [mul_comm ‖FourierTransform f n‖]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left h₁.le (by linarith [exercise_4_7_9_bounds.1])) (norm_nonneg _)
  have hs := sq_nonneg (‖FourierTransform g n‖ - 1 / |(n:ℝ)|)
  rw [sub_sq,div_pow,one_pow,sq_abs] at hs
  nlinarith [norm_nonneg (FourierTransform f n)]

theorem remark_5_5_2_uniform (hf : ContinuousPeriodic f)
    (hd : ∀ x, HasDerivAt f (g x) x) (hc : Continuous g) :
    UniformLimitIn dist (fun N => fourierSum N f) f := by
  have hg := derivativePeriodic hf hd hc
  apply extendedAbsoluteFourierUniformLimit hf
  apply Summable.of_norm_bounded_eventually ((extendedPlancherel hg).1.summable.add
    (Real.summable_one_div_int_pow.mpr (show 1 < (2:ℕ) by decide)))
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with n hn
  rw [norm_norm]
  exact derivativeCoefficientBound hf hd hc hn

abbrev ContinuouslyDifferentiableFourierUniform := @remark_5_5_2_uniform

end

end Tao.Analysis2.Chapter05
