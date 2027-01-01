import Tao.Analysis2.Chapter05.RescaledFourierSums
import Tao.Analysis2.Chapter05.FourierDerivative

/-! Exercise 5.5.6(c), PDF 125. Use Plancherel on the
unit period after evaluating the input at Lx. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter03 Filter Topology Complex

variable {L : ℝ} {f : ℝ → ℂ}

private theorem extendedPeriodCoefficient (hp : Periodic L f) (hc : Continuous f) (n : ℤ) :
    periodCoefficient L f n = FourierTransform (rescaleInput L f) n :=
  (periodCoefficientFormula hp hc n).trans
    (congrFun (fourierTransformExtension (unitPeriodInput hp hc)) n).symm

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
