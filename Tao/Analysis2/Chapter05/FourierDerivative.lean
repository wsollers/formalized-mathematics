import Tao.Analysis2.Chapter05.DifferentiableFourierSeries
import Tao.Analysis2.Chapter05.UniformFourierSeries
import Tao.Analysis2.Chapter05.PlancherelTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Integral representation of extended Fourier coefficients for
the remaining applications in §5.5. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

variable {f : ℝ → ℂ}

theorem transformIntegral (hc : Continuous f) (n : ℤ) :
    FourierTransform f n = ∫ t in (0:ℝ)..1, f t * character (-n) t := by
  rw [extendedCoefficientIntegral,complexIntegralBridge zero_le_one
    (show Continuous (fun t => f t * character (-n) t) from hc.mul (p113_l29 _).2)]

end

end Tao.Analysis2.Chapter05
