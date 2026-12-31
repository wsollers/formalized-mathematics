import Tao.Analysis2.Chapter05.ContinuousTrigFourier
import Tao.Analysis2.Chapter05.FourierDerivative

/-! Exercise 5.5.1 (PDF 123). Split the exponential into cosine
and sine and pair each positive frequency with its opposite. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter03 Complex Filter Topology

variable {f : ℝ → ℂ}

theorem trigCoefficients (hf : ContinuousPeriodic f) (n : ℕ) :
    FourierTransform f n = (cosineCoefficient f n - I * sineCoefficient f n)/2 ∧
    FourierTransform f (-n) = (cosineCoefficient f n + I * sineCoefficient f n)/2 := by
  have formulas := continuousTrigCoefficients ⟨f, hf⟩ n
  simp only [← fourierTransformExtension] at formulas
  exact formulas

theorem trigPartialSums (hf : ContinuousPeriodic f) (N : ℕ) :
    trigFourierSum N f = fourierSum N f := by
  have same := continuousTrigPartialSums ⟨f, hf⟩ N
  simp only [continuousFourierSum, ← fourierTransformExtension] at same
  exact same

theorem exercise_5_5_1_b (hf : ContinuousPeriodic f)
    (ha : Summable (fun k : ℕ => ‖cosineCoefficient f (k+1)‖))
    (hb : Summable (fun k : ℕ => ‖sineCoefficient f (k+1)‖)) :
    UniformLimitIn dist (fun N => trigFourierSum N f) f := by
  simp_rw [trigPartialSums hf]
  apply extendedAbsoluteFourierUniformLimit hf
  have hu : Summable (cosineCoefficient f) :=
    summable_norm_iff.mp ((summable_nat_add_iff 1).mp ha)
  have hv : Summable (sineCoefficient f) :=
    summable_norm_iff.mp ((summable_nat_add_iff 1).mp hb)
  apply Summable.norm
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simp_rw [fun n => (trigCoefficients hf n).1]
    exact (hu.sub (hv.mul_left I)).div_const _
  · simp_rw [fun n => (trigCoefficients hf n).2]
    exact (hu.add (hv.mul_left I)).div_const _

abbrev TrigFourierUniformConvergence := @exercise_5_5_1_b

end

end Tao.Analysis2.Chapter05
