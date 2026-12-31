import Tao.Analysis2.Chapter05.AbsoluteFourierSeries
import Tao.Analysis2.Chapter05.ContinuousPlancherel

/-! Compatibility of Theorem 5.5.4 with the extended integral
used by later applications in §5.5. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

theorem extendedPlancherel {f : ℝ → ℂ} (periodic : ContinuousPeriodic f) :
    HasSum (fun n => ‖FourierTransform f n‖ ^ 2) (PeriodicNorm f ^ 2) ∧
    Summable (fun n => |‖FourierTransform f n‖ ^ 2|) := by
  have result := theorem_5_5_4 ⟨f, periodic⟩
  simp only [← fourierTransformExtension, ← periodicNormExtension] at result
  exact result

end

end Tao.Analysis2.Chapter05
