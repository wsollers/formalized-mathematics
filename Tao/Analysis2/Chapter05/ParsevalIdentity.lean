import Tao.Analysis2.Chapter05.RealParsevalIdentity
import Tao.Analysis2.Chapter05.PlancherelTheorem

/-! Exercise 5.5.5, PDF 124. Subtract the Plancherel formulas for
the sum and difference. Apply the resulting real identity again
with the first input multiplied by i to recover the imaginary part. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Complex
open scoped ComplexConjugate

variable {f g : ℝ → ℂ}

private theorem extendedRealPairings (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) :
    HasSum (fun n => (FourierTransform f n * conj (FourierTransform g n)).re)
      (PeriodicInner f g).re := by
  have series := realPairingsSum ⟨f, hf⟩ ⟨g, hg⟩
  simp only [← fourierTransformExtension, ← periodicInnerExtension] at series
  exact series

theorem exercise_5_5_5 (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) :
    HasSum (fun n => FourierTransform f n * conj (FourierTransform g n)) (PeriodicInner f g) := by
  rw [Complex.hasSum_iff]
  refine ⟨extendedRealPairings hf hg,?_⟩
  have hi := (extendedRealPairings (scalePeriodic I hf) hg).neg
  have he (n : ℤ) : FourierTransform (fun x => I * f x) n = I * FourierTransform f n :=
    innerScaleLeft hf (p113_l29 n) I
  simpa only [innerScaleLeft hf hg I,he,mul_assoc,I_mul_re,neg_neg] using hi

abbrev ParsevalIdentity := @exercise_5_5_5

theorem p124_l17 (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) :
    (∫ x in (0:ℝ)..1, f x * conj (g x)) =
      ∑' n, FourierTransform f n * conj (FourierTransform g n) := by
  rw [← periodicInnerBridge hf.2 hg.2,(exercise_5_5_5 hf hg).tsum_eq]

abbrev ParsevalIntegralFormula := @p124_l17

end

end Tao.Analysis2.Chapter05
