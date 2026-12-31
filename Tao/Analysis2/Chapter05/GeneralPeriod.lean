import Tao.Analysis2.Chapter05.FourierDerivative

/-! Exercise 5.5.6, PDF 124–125. Compress the period to one by
evaluating the input at Lx. Use this same substitution in the
coefficient integral, residual energy and Plancherel identity. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter03 Filter Topology Complex

variable {L : ℝ} {f : ℝ → ℂ}

def periodCoefficient (L : ℝ) (f : ℝ → ℂ) (n : ℤ) :=
  (1/(L:ℂ)) * complexIntegral 0 L (fun x => f x * character (-n) (x/L))

def periodPartialSum (L : ℝ) (f : ℝ → ℂ) (N : ℕ) (x : ℝ) :=
  ∑ n ∈ frequencyBand N, periodCoefficient L f n * character n (x/L)

def rescaleInput (L : ℝ) (f : ℝ → ℂ) (x : ℝ) := f (L*x)

theorem rescaleContinuous (hp : Periodic L f) (hc : Continuous f) :
    ContinuousPeriodic (rescaleInput L f) := by
  refine ⟨⟨zero_lt_one,fun x => ?_⟩,hc.comp (continuous_const.mul continuous_id)⟩
  rw [rescaleInput,rescaleInput,mul_add,mul_one,hp.2]

theorem periodCoefficientFormula (hp : Periodic L f) (hc : Continuous f) (n : ℤ) :
    periodCoefficient L f n = FourierTransform (rescaleInput L f) n := by
  have ht : Continuous (fun x => f x * character (-n) (x/L)) :=
    hc.mul ((p113_l29 (-n)).2.comp (continuous_id.div_const _))
  have he := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun x => f x * character (-n) (x/L)) hp.1.ne'
  simp only [mul_zero,mul_one,mul_div_cancel_left₀ _ hp.1.ne',real_smul,ofReal_inv] at he
  rw [periodCoefficient,complexIntegralBridge hp.1.le ht,
    transformIntegral (rescaleContinuous hp hc).2,one_div]
  exact he.symm

theorem rescalePartialSum (hp : Periodic L f) (hc : Continuous f) (N : ℕ) (x : ℝ) :
    periodPartialSum L f N (L*x) = fourierSum N (rescaleInput L f) x := by
  rw [periodPartialSum,fourierSum,trigSumAt,mul_div_cancel_left₀ _ hp.1.ne']
  simp_rw [periodCoefficientFormula hp hc]

theorem rescaleEnergy (hp : Periodic L f) (hc : Continuous f) (N : ℕ) :
    (∫ x in (0:ℝ)..L, ‖f x - periodPartialSum L f N x‖^2) =
      L * PeriodicNorm (rescaleInput L f - fourierSum N (rescaleInput L f))^2 := by
  have ht := rescaleContinuous hp hc
  have he := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun t => ‖f t - periodPartialSum L f N t‖^2) L
  simp only [rescalePartialSum hp hc,mul_zero,mul_one,smul_eq_mul] at he
  rw [fourierSum,(extendedNormFormula (subPeriodic ht (periodicTrigSum N _))).2.1,squareIntegral]
  exact he.symm

theorem exercise_5_5_6_a (hp : Periodic L f) (hc : Continuous f) :
    Tendsto (fun N => ∫ x in (0:ℝ)..L, ‖f x - periodPartialSum L f N x‖^2) atTop (𝓝 0) := by
  simp_rw [rescaleEnergy hp hc]
  simpa using ((extendedFourierResidualLimit (rescaleContinuous hp hc)).pow 2).const_mul L

abbrev GeneralPeriodMeanSquareConvergence := @exercise_5_5_6_a

theorem exercise_5_5_6_b (hp : Periodic L f) (hc : Continuous f)
    (hs : Summable (fun n => ‖periodCoefficient L f n‖)) :
    UniformLimitIn dist (periodPartialSum L f) f := by
  simp_rw [periodCoefficientFormula hp hc] at hs
  intro ε hε
  obtain ⟨N,hN,h⟩ := extendedAbsoluteFourierUniformLimit (rescaleContinuous hp hc) hs ε hε
  refine ⟨N,hN,fun n hn x => ?_⟩
  have ht := h n hn (x/L)
  dsimp only at ht
  rwa [← rescalePartialSum hp hc,rescaleInput,mul_div_cancel₀ _ hp.1.ne'] at ht

abbrev GeneralPeriodUniformConvergence := @exercise_5_5_6_b

theorem exercise_5_5_6_c (hp : Periodic L f) (hc : Continuous f) :
    HasSum (fun n => ‖periodCoefficient L f n‖^2) ((1/L) * ∫ x in (0:ℝ)..L, ‖f x‖^2) := by
  have ht := rescaleContinuous hp hc
  have he := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun t => ‖f t‖^2) hp.1.ne'
  simp only [mul_zero,mul_one,smul_eq_mul] at he
  have h := (extendedPlancherel ht).1
  rw [(extendedNormFormula ht).2.1,squareIntegral] at h
  simp_rw [periodCoefficientFormula hp hc,one_div,← he]
  exact h

abbrev GeneralPeriodPlancherel := @exercise_5_5_6_c

end

end Tao.Analysis2.Chapter05
