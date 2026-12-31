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

theorem p121_l60 (hf : ContinuousPeriodic f)
    (hs : Summable (fun n => ‖FourierTransform f n‖)) :
    Tendsto (fun N => PeriodicSup (f-fourierSum N f)) atTop (𝓝 0) := by
  have ht := extendedAbsoluteFourierUniformLimit hf hs
  have hu : ConvergesIn PeriodicDistance 1 (partialFourierMap f) (asPeriodic hf) :=
    (proposition_3_4_4 (distLaws ℂ) (fun n => (partialFourierMap f n).val)
      (asPeriodic hf).val).mpr ht
  have hv := (p053_l03 exercise_5_1_3.1 ..).1.mp hu
  simp_rw [exercise_5_1_3.1.symm _ (asPeriodic hf),p109_l35] at hv
  exact hv

abbrev FourierUniformNormLimit := @p121_l60

end

end Tao.Analysis2.Chapter05
