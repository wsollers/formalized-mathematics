import Tao.Analysis2.Chapter05.ContinuousTrigFourier

/-! Exercise 5.5.2(c), PDF 123. Each cosine contributes half its
coefficient to each of the two opposite exponential frequencies. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Complex

variable {f : ℝ → ℂ}

theorem trigCoefficients (hf : ContinuousPeriodic f) (n : ℕ) :
    ContinuousFourierTransform ⟨f, hf⟩ n = (cosineCoefficient f n - I * sineCoefficient f n)/2 ∧
    ContinuousFourierTransform ⟨f, hf⟩ (-n) = (cosineCoefficient f n + I * sineCoefficient f n)/2 :=
  continuousTrigCoefficients ⟨f, hf⟩ n

theorem cosineOnlyCoefficients (periodic : ContinuousPeriodic f) {n : ℕ}
    (vanishes : sineCoefficient f n = 0) :
    ContinuousFourierTransform ⟨f, periodic⟩ n = cosineCoefficient f n / 2 ∧
    ContinuousFourierTransform ⟨f, periodic⟩ (-n) = cosineCoefficient f n / 2 := by
  simpa only [vanishes, mul_zero, sub_zero, add_zero] using trigCoefficients periodic n

end

end Tao.Analysis2.Chapter05
