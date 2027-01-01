import Tao.Analysis2.Chapter05.RescaledFourierSums
import Tao.Analysis2.Chapter05.FourierDerivative

/-! Exercise 5.5.6, PDF 124–125. Compress the period to one by
evaluating the input at Lx. Use this same substitution in the
coefficient integral, residual energy and Plancherel identity. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter03 Filter Topology Complex

variable {L : ℝ} {f : ℝ → ℂ}

private theorem extendedPeriodCoefficient (hp : Periodic L f) (hc : Continuous f) (n : ℤ) :
    periodCoefficient L f n = FourierTransform (rescaleInput L f) n :=
  (periodCoefficientFormula hp hc n).trans
    (congrFun (fourierTransformExtension (unitPeriodInput hp hc)) n).symm

private theorem extendedRescalePartialSum (hp : Periodic L f) (hc : Continuous f) (N : ℕ) (x : ℝ) :
    periodPartialSum L f N (L*x) = fourierSum N (rescaleInput L f) x := by
  rw [periodPartialSum, fourierSum, trigSumAt, mul_div_cancel_left₀ _ hp.1.ne']
  simp_rw [extendedPeriodCoefficient hp hc]

theorem exercise_5_5_6_b (hp : Periodic L f) (hc : Continuous f)
    (hs : Summable (fun n => ‖periodCoefficient L f n‖)) :
    UniformLimitIn dist (periodPartialSum L f) f := by
  simp_rw [extendedPeriodCoefficient hp hc] at hs
  intro ε hε
  obtain ⟨N,hN,h⟩ := extendedAbsoluteFourierUniformLimit (rescaleContinuous hp hc) hs ε hε
  refine ⟨N,hN,fun n hn x => ?_⟩
  have ht := h n hn (x/L)
  dsimp only at ht
  rwa [← extendedRescalePartialSum hp hc,rescaleInput,mul_div_cancel₀ _ hp.1.ne'] at ht

abbrev GeneralPeriodUniformConvergence := @exercise_5_5_6_b

theorem exercise_5_5_6_c (hp : Periodic L f) (hc : Continuous f) :
    HasSum (fun n => ‖periodCoefficient L f n‖^2) ((1/L) * ∫ x in (0:ℝ)..L, ‖f x‖^2) := by
  have ht := rescaleContinuous hp hc
  have he := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun t => ‖f t‖^2) hp.1.ne'
  simp only [mul_zero,mul_one,smul_eq_mul] at he
  have h := (extendedPlancherel ht).1
  rw [(extendedNormFormula ht).2.1,squareIntegral] at h
  simp_rw [extendedPeriodCoefficient hp hc,one_div,← he]
  exact h

abbrev GeneralPeriodPlancherel := @exercise_5_5_6_c

end

end Tao.Analysis2.Chapter05
