import Tao.Analysis2.Chapter05.UnboundedFourierSums

/-! Remark 5.5.2, PDF 121. Pointwise convergence would imply
boundedness at zero, and uniform convergence implies pointwise convergence. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter01 Chapter03

/-- For the same continuous periodic input, the symmetric partial
sums converge in mean square but have no pointwise or uniform limit. -/
theorem remark_5_5_2 :
    ∃ f : ContinuousPeriodicFunction,
      ConvergesIn MeanSquareDistance 1 (continuousPartialFourierMap f) (asPeriodic f.property) ∧
      (¬∃ g, PointwiseIn dist (fun N => continuousFourierSum N f) g) ∧
      (¬∃ g, UniformLimitIn dist (fun N => continuousFourierSum N f) g) := by
  obtain ⟨f, unbounded⟩ := remark_5_5_2_divergence
  have failsAtZero : ¬∃ g, PointwiseIn dist (fun N => continuousFourierSum N f) g := by
    rintro ⟨g, pointwise⟩
    obtain ⟨M, upper⟩ := (convergenceBridge.mp (pointwise 0)).norm.bddAbove_range
    exact unbounded ⟨M, fun N => upper ⟨N, rfl⟩⟩
  refine ⟨f, theorem_5_5_1 f, failsAtZero, ?_⟩
  rintro ⟨g, uniform⟩
  exact failsAtZero ⟨g, exercise_3_2_2_a (distLaws ℂ) uniform⟩

abbrev FourierConvergenceModesFail := remark_5_5_2

end

end Tao.Analysis2.Chapter05
