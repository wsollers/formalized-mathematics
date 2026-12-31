import Tao.Analysis2.Chapter05.FourierTheorem
import Tao.Analysis2.Chapter05.ContinuousAbsoluteFourier

/-! Theorem 5.5.3 (PDF 121). Apply the argument of the M-test
to symmetric bands. The positive and negative frequencies in the
tail together contribute at most the corresponding absolute sum.
Completeness produces the uniform limit. Uniqueness of the mean
square limit identifies it with the original function. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Filter Topology Chapter01 Chapter03 Chapter04

variable {f : ℝ → ℂ}

theorem theorem_5_5_3 (hf : ContinuousPeriodic f)
    (hs : Summable (fun n => ‖FourierTransform f n‖)) :
    UniformLimitIn dist (fun N => fourierSum N f) f := by
  obtain ⟨F,hF,_⟩ := p121_l28 (FourierTransform f) hs
  have agreement : FourierTransform f = ContinuousFourierTransform ⟨f, hf⟩ :=
    fourierTransformExtension ⟨f, hf⟩
  rw [agreement] at hF
  rw [(p121_l44 ⟨f, hf⟩ hF).2] at hF
  simp only [fourierSum, agreement]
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
