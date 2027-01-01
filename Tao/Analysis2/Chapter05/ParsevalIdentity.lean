import Tao.Analysis2.Chapter05.RealParsevalIdentity
import Tao.Analysis2.Chapter05.DifferentiableFourierSeries

/-! Exercise 5.5.5, PDF 124. Apply the real identity again with
the first input multiplied by i to recover the imaginary part. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Complex
open scoped ComplexConjugate

/-- The second application gives the negatives of the imaginary
parts, since the pairing is linear in the first argument. -/
theorem exercise_5_5_5 (f g : ContinuousPeriodicFunction) :
    HasSum (fun n => ContinuousFourierTransform f n * conj (ContinuousFourierTransform g n))
      (ContinuousPeriodicInner f g) := by
  rw [Complex.hasSum_iff]
  refine ⟨realPairingsSum f g, ?_⟩
  have rotated := (realPairingsSum (scaledInput I f) g).neg
  have linear : ContinuousPeriodicInner (scaledInput I f) g = I * ContinuousPeriodicInner f g :=
    (lemma_5_2_5_c f.property g.property g.property I).2
  simpa only [linear, scaledCoefficient, mul_assoc, I_mul_re, neg_neg] using rotated

abbrev ParsevalIdentity := exercise_5_5_5

theorem p124_l17 (f g : ContinuousPeriodicFunction) :
    (∫ x in (0:ℝ)..1, f.val x * conj (g.val x)) =
      ∑' n, ContinuousFourierTransform f n * conj (ContinuousFourierTransform g n) := by
  rw [← continuousPeriodicInnerValue f g, (exercise_5_5_5 f g).tsum_eq]

abbrev ParsevalIntegralFormula := p124_l17

end

end Tao.Analysis2.Chapter05
