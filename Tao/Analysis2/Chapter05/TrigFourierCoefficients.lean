import Tao.Analysis2.Chapter05.ContinuousTrigFourier
import Tao.Analysis2.Chapter05.FourierDerivative

/-! Transfer the coefficient identities of Exercise 5.5.1 to
the extended integral used in the periodic quadratic example. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Complex

variable {f : ℝ → ℂ}

theorem trigCoefficients (hf : ContinuousPeriodic f) (n : ℕ) :
    FourierTransform f n = (cosineCoefficient f n - I * sineCoefficient f n)/2 ∧
    FourierTransform f (-n) = (cosineCoefficient f n + I * sineCoefficient f n)/2 := by
  have formulas := continuousTrigCoefficients ⟨f, hf⟩ n
  simp only [← fourierTransformExtension] at formulas
  exact formulas

end

end Tao.Analysis2.Chapter05
