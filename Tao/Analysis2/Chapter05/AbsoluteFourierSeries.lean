import Tao.Analysis2.Chapter05.FourierTheorem
import Tao.Analysis2.Chapter05.BilateralFourierSums

/-! Theorem 5.5.3 (PDF 121). Apply the argument of the M-test
to symmetric bands. The positive and negative frequencies in the
tail together contribute at most the corresponding absolute sum.
Completeness produces the uniform limit. Uniqueness of the mean
square limit identifies it with the original function. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Filter Topology Chapter01 Chapter03 Chapter04

variable {f : ℝ → ℂ}

theorem p121_l44 (hf : ContinuousPeriodic f) {F : PeriodicMap}
    (ht : UniformLimitIn dist (fun N => fourierSum N f) (values F)) :
    F = asPeriodic hf := by
  have hm := exercise_5_2_6_a (partialFourierMap f) F ht
  exact proposition_1_1_20 exercise_5_2_4 hm (extendedFourierConvergence hf)

abbrev IdentifyFourierUniformLimit := @p121_l44

theorem theorem_5_5_3 (hf : ContinuousPeriodic f)
    (hs : Summable (fun n => ‖FourierTransform f n‖)) :
    UniformLimitIn dist (fun N => fourierSum N f) f := by
  obtain ⟨F,hF,_⟩ := p121_l28 (FourierTransform f) hs
  rw [p121_l44 hf hF] at hF
  exact hF

abbrev AbsoluteFourierUniformConvergence := @theorem_5_5_3

theorem p121_l60 (hf : ContinuousPeriodic f)
    (hs : Summable (fun n => ‖FourierTransform f n‖)) :
    Tendsto (fun N => PeriodicSup (f-fourierSum N f)) atTop (𝓝 0) := by
  have ht := theorem_5_5_3 hf hs
  have hu : ConvergesIn PeriodicDistance 1 (partialFourierMap f) (asPeriodic hf) :=
    (proposition_3_4_4 (distLaws ℂ) (fun n => (partialFourierMap f n).val)
      (asPeriodic hf).val).mpr ht
  have hv := (p053_l03 exercise_5_1_3.1 ..).1.mp hu
  simp_rw [exercise_5_1_3.1.symm _ (asPeriodic hf),p109_l35] at hv
  exact hv

abbrev FourierUniformNormLimit := @p121_l60

end

end Tao.Analysis2.Chapter05
