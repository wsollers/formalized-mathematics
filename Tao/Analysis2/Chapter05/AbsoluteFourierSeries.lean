import Tao.Analysis2.Chapter05.FourierTheorem
import Tao.Analysis2.Chapter05.ContinuousAbsoluteFourier

/-! Compatibility with extended Fourier coefficients for the
applications of Theorem 5.5.3 in the exercises of §5.5. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter03

variable {f : ℝ → ℂ}

/-- Apply Theorem 5.5.3 to a continuous periodic function
whose coefficients are written using the extended integral. -/
theorem extendedAbsoluteFourierUniformLimit (periodic : ContinuousPeriodic f)
    (absolute : Summable (fun n => ‖FourierTransform f n‖)) :
    UniformLimitIn dist (fun N => fourierSum N f) f := by
  have agreement : FourierTransform f = ContinuousFourierTransform ⟨f, periodic⟩ :=
    fourierTransformExtension ⟨f, periodic⟩
  rw [agreement] at absolute
  simp only [fourierSum, agreement]
  exact theorem_5_5_3 ⟨f, periodic⟩ absolute

end

end Tao.Analysis2.Chapter05
