import Tao.Analysis2.Chapter05.FourierProjection
import Tao.Analysis2.Chapter05.BilateralFourierSums

/-! Theorem 5.5.3, PDF 121. Identify the uniform limit of the
symmetric partial sums by uniqueness of limits in mean square. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Filter Topology Chapter01 Chapter03

/-- Lines 44–58. The root mean square is bounded by the supremum
norm, so the partial sums converge in mean square to F. By the
Fourier theorem they also converge in that metric to f. -/
theorem p121_l44 (f : ContinuousPeriodicFunction) {F : PeriodicMap}
    (uniform : UniformLimitIn dist (fun N => continuousFourierSum N f) (values F)) :
    Tendsto (fun N => MeanSquareDistance F (continuousPartialFourierMap f N)) atTop (𝓝 0) ∧
      F = asPeriodic f.property := by
  have meanSquare := exercise_5_2_6_a (continuousPartialFourierMap f) F uniform
  refine ⟨?_, proposition_1_1_20 exercise_5_2_4 meanSquare (theorem_5_5_1 f)⟩
  have distances := (p053_l03 exercise_5_2_4 ..).1.mp meanSquare
  simp_rw [exercise_5_2_4.symm _ F] at distances
  exact distances

abbrev IdentifyFourierUniformLimit := @p121_l44

end

end Tao.Analysis2.Chapter05
