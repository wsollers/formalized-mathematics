import Tao.Analysis2.Chapter05.DifferentiableFourierSeries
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

theorem derivativePeriodic (hf : ContinuousPeriodic f) (hd : ∀ x, HasDerivAt f (g x) x)
    (hc : Continuous g) : ContinuousPeriodic g := by
  refine ⟨⟨zero_lt_one,fun x => ?_⟩,hc⟩
  have h := (hd (x+1)).scomp x ((hasDerivAt_id' x).add_const 1)
  rw [one_smul,show (f ∘ fun t => t + 1) = f from funext hf.1.2] at h
  exact h.unique (hd x)

theorem transformIntegral (hc : Continuous f) (n : ℤ) :
    FourierTransform f n = ∫ t in (0:ℝ)..1, f t * character (-n) t := by
  rw [extendedCoefficientIntegral,complexIntegralBridge zero_le_one
    (show Continuous (fun t => f t * character (-n) t) from hc.mul (p113_l29 _).2)]

theorem exercise_5_5_4 (hf : ContinuousPeriodic f) (hd : ∀ x, HasDerivAt f (g x) x)
    (hc : Continuous g) :
    ContinuousPeriodic g ∧ ∀ n : ℤ, FourierTransform g n = angularFactor n * FourierTransform f n := by
  refine ⟨derivativePeriodic hf hd hc,fun n => ?_⟩
  have hv := p113_l29 (-n)
  have hv' : Continuous (fun x => character (-n) x * angularFactor (-n:ℤ)) :=
    hv.2.mul continuous_const
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hf.2.continuousOn hv.2.continuousOn (fun x _ => hd x)
    (fun x _ => harmonicDerivative ((-n:ℤ):ℝ) x) (hc.intervalIntegrable 0 1)
    (hv'.intervalIntegrable 0 1)
  have h₁ : f 1 = f 0 := by simpa using hf.1.2 0
  have h₂ : character (-n) 1 = character (-n) 0 := by simpa using hv.1.2 0
  have ha : angularFactor (-n:ℤ) = -angularFactor n := by
    unfold angularFactor
    push_cast
    ring
  simp_rw [← mul_assoc,intervalIntegral.integral_mul_const,h₁,h₂,sub_self,zero_sub,ha] at he
  rw [transformIntegral hc,transformIntegral hf.2]
  rw [mul_neg,neg_inj] at he
  rw [← he,mul_comm]
  rfl

abbrev FourierTransformDerivative := @exercise_5_5_4

theorem derivativeCoefficientBound (hf : ContinuousPeriodic f)
    (hd : ∀ x, HasDerivAt f (g x) x) (hc : Continuous g) {n : ℤ} (hn : n ≠ 0) :
    ‖FourierTransform f n‖ ≤ ‖FourierTransform g n‖^2 + 1 / (n:ℝ)^2 := by
  have h₁ : 0 < |(n:ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have hm : ‖FourierTransform f n‖ ≤ ‖FourierTransform g n‖ * (1 / |(n:ℝ)|) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ h₁,(exercise_5_5_4 hf hd hc).2 n,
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
