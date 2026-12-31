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

/-- Theorem 5.5.3, PDF 121. Absolute convergence of the Fourier
coefficients gives uniform convergence of the symmetric sums to f. -/
theorem theorem_5_5_3 (f : ContinuousPeriodicFunction)
    (absolute : Summable (fun n => ‖ContinuousFourierTransform f n‖)) :
    UniformLimitIn dist (fun N => continuousFourierSum N f) f.val := by
  obtain ⟨F, uniform, _⟩ := p121_l28 (ContinuousFourierTransform f) absolute
  have identify : F = asPeriodic f.property := (p121_l44 f uniform).2
  rw [identify] at uniform
  exact uniform

abbrev AbsoluteFourierUniformConvergence := theorem_5_5_3

/-- Lines 59–70. Replace the uniform limit F by f in the supremum
norm estimate obtained from the bilateral M-test. -/
theorem p121_l60 (f : ContinuousPeriodicFunction)
    (absolute : Summable (fun n => ‖ContinuousFourierTransform f n‖)) :
    Tendsto (fun N => PeriodicSup (f.val - continuousFourierSum N f)) atTop (𝓝 0) := by
  obtain ⟨F, uniform, normLimit⟩ := p121_l28 (ContinuousFourierTransform f) absolute
  rw [(p121_l44 f uniform).2] at normLimit
  exact normLimit

abbrev FourierUniformNormLimit := p121_l60

end

end Tao.Analysis2.Chapter05
