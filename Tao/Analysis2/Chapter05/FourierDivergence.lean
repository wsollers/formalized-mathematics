import Tao.Analysis2.Chapter05.UnboundedFourierSums
import Tao.Analysis2.Chapter05.PlancherelTheorem

/-! Remark 5.5.2, PDF 121. Pointwise convergence would imply
boundedness at zero, and uniform convergence implies pointwise convergence. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter01 Chapter03 Filter Topology Set

theorem coefficientDifference (f g : PeriodicMap) (n : ℤ) :
    dist (FourierTransform (values f) n) (FourierTransform (values g) n) ≤
    PeriodicDistance f g := by
  have estimate := continuousCoefficientDifference f g n
  simp only [← fourierTransformExtension] at estimate
  exact estimate

theorem remark_5_5_2 :
    ∃ f, ContinuousPeriodic f ∧
      (¬∃ g, PointwiseIn dist (fun N => fourierSum N f) g) ∧
      (¬∃ g, UniformLimitIn dist (fun N => fourierSum N f) g) := by
  obtain ⟨input, unbounded⟩ := remark_5_5_2_divergence
  let f := input.val
  have hf : ContinuousPeriodic f := input.property
  have he : ¬∃ M : ℝ, ∀ N, ‖fourierSum N f 0‖ ≤ M := by
    simp only [f, fourierSum, fourierTransformExtension]
    exact unbounded
  have hn : ¬∃ g, PointwiseIn dist (fun N => fourierSum N f) g := by
    rintro ⟨g,hg⟩
    obtain ⟨M,hM⟩ := (convergenceBridge.mp (hg 0)).norm.bddAbove_range
    exact he ⟨M,fun N => hM ⟨N,rfl⟩⟩
  exact ⟨f,hf,hn,fun ⟨g,hg⟩ => hn ⟨g,exercise_3_2_2_a (distLaws ℂ) hg⟩⟩

abbrev FourierConvergenceModesFail := remark_5_5_2

end

end Tao.Analysis2.Chapter05
