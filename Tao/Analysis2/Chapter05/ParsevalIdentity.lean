import Tao.Analysis2.Chapter05.PlancherelTheorem

/-! Exercise 5.5.5, PDF 124. Subtract the Plancherel formulas for
the sum and difference. Apply the resulting real identity again
with the first input multiplied by i to recover the imaginary part. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Complex
open scoped ComplexConjugate

variable {f g : ℝ → ℂ}

theorem polarizationPeriodic (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) :
    (PeriodicNorm (f+g)^2 - PeriodicNorm (f-g)^2) / 4 = (PeriodicInner f g).re := by
  have hp := congrArg Complex.re (extendedNormFormula (sumPeriodic hf hg)).2.2
  have hm := congrArg Complex.re (extendedNormFormula (subPeriodic hf hg)).2.2
  rw [innerSumLeft hf hg (sumPeriodic hf hg),innerSumRight hf hf hg,innerSumRight hg hf hg,
    extendedInnerHermitian hf hg,add_re,add_re,add_re,conj_re,ofReal_re] at hp
  rw [innerDifferenceLeft hf hg (subPeriodic hf hg),innerDifferenceRight hf hf hg,
    innerDifferenceRight hg hf hg,extendedInnerHermitian hf hg,sub_re,sub_re,sub_re,conj_re,ofReal_re] at hm
  linarith

theorem polarizationCoefficients (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) (n : ℤ) :
    (‖FourierTransform (f+g) n‖^2 - ‖FourierTransform (f-g) n‖^2) / 4 =
      (FourierTransform f n * conj (FourierTransform g n)).re := by
  unfold FourierTransform definition_5_3_7
  rw [innerSumLeft hf hg (p113_l29 n),innerDifferenceLeft hf hg (p113_l29 n),
    Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,add_re,add_im,sub_re,sub_im,mul_re,conj_re,conj_im]
  ring

theorem exercise_5_5_5_real (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) :
    HasSum (fun n => (FourierTransform f n * conj (FourierTransform g n)).re)
      (PeriodicInner f g).re := by
  have h := ((theorem_5_5_4 (sumPeriodic hf hg)).1.sub
    (theorem_5_5_4 (subPeriodic hf hg)).1).div_const 4
  simpa only [polarizationPeriodic hf hg,polarizationCoefficients hf hg] using h

abbrev RealParsevalIdentity := @exercise_5_5_5_real

theorem exercise_5_5_5 (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) :
    HasSum (fun n => FourierTransform f n * conj (FourierTransform g n)) (PeriodicInner f g) := by
  rw [Complex.hasSum_iff]
  refine ⟨exercise_5_5_5_real hf hg,?_⟩
  have hi := (exercise_5_5_5_real (scalePeriodic I hf) hg).neg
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
