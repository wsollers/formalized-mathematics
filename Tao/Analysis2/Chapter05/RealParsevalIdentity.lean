import Tao.Analysis2.Chapter05.ContinuousPlancherel

/-! Exercise 5.5.5, first assertion (PDF 124).
Subtract the Plancherel formulas for f + g and f − g.
Summability permits taking the real part outside the series. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Complex
open scoped ComplexConjugate

def periodicAddition (f g : ContinuousPeriodicFunction) : ContinuousPeriodicFunction :=
  ⟨f.val + g.val, sumPeriodic f.property g.property⟩

private lemma innerAdditionLeft (f g h : ContinuousPeriodicFunction) :
    ContinuousPeriodicInner (periodicAddition f g) h =
      ContinuousPeriodicInner f h + ContinuousPeriodicInner g h :=
  (lemma_5_2_5_c f.property g.property h.property 0).1

private lemma innerAdditionRight (f g h : ContinuousPeriodicFunction) :
    ContinuousPeriodicInner f (periodicAddition g h) =
      ContinuousPeriodicInner f g + ContinuousPeriodicInner f h :=
  (lemma_5_2_5_d f.property g.property h.property 0).1

private lemma innerPairingReverse (f g : ContinuousPeriodicFunction) :
    ContinuousPeriodicInner g f = conj (ContinuousPeriodicInner f g) :=
  lemma_5_2_5_a f.property g.property

private lemma continuousInnerDifferenceRight (f g h : ContinuousPeriodicFunction) :
    ContinuousPeriodicInner f (periodicDifference g h) =
      ContinuousPeriodicInner f g - ContinuousPeriodicInner f h := by
  rw [innerPairingReverse _ f, continuousInnerDifferenceLeft, map_sub,
    ← innerPairingReverse g f, ← innerPairingReverse h f]

theorem polarizationPeriodic (f g : ContinuousPeriodicFunction) :
    (ContinuousPeriodicNorm (periodicAddition f g) ^ 2 -
      ContinuousPeriodicNorm (periodicDifference f g) ^ 2) / 4 =
        (ContinuousPeriodicInner f g).re := by
  have self (u : ContinuousPeriodicFunction) :
      (ContinuousPeriodicInner u u).re = ContinuousPeriodicNorm u ^ 2 :=
    (congrArg Complex.re (p111_l33 u.property).2.2).trans (ofReal_re _)
  rw [← self, ← self, innerAdditionLeft, innerAdditionRight, innerAdditionRight,
    continuousInnerDifferenceLeft, continuousInnerDifferenceRight,
    continuousInnerDifferenceRight, innerPairingReverse f g]
  simp only [add_re, sub_re, conj_re]
  ring

theorem polarizationCoefficients (f g : ContinuousPeriodicFunction) (n : ℤ) :
    (‖ContinuousFourierTransform (periodicAddition f g) n‖ ^ 2 -
      ‖ContinuousFourierTransform (periodicDifference f g) n‖ ^ 2) / 4 =
        (ContinuousFourierTransform f n * conj (ContinuousFourierTransform g n)).re := by
  unfold ContinuousFourierTransform
  rw [innerAdditionLeft, continuousInnerDifferenceLeft, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, add_re, add_im, sub_re, sub_im,
    mul_re, conj_re, conj_im]
  ring

theorem realPairingsSum (f g : ContinuousPeriodicFunction) :
    HasSum (fun n => (ContinuousFourierTransform f n * conj (ContinuousFourierTransform g n)).re)
      (ContinuousPeriodicInner f g).re := by
  have difference := ((theorem_5_5_4 (periodicAddition f g)).1.sub
    (theorem_5_5_4 (periodicDifference f g)).1).div_const 4
  simpa only [polarizationPeriodic f g, polarizationCoefficients f g] using difference

/-- The printed real part is outside the sum. Bound each product
by the two squares to obtain convergence of the complex series. -/
theorem pairedSeriesSummable (f g : ContinuousPeriodicFunction) :
    Summable (fun n => ContinuousFourierTransform f n * conj (ContinuousFourierTransform g n)) := by
  apply Summable.of_norm_bounded
    ((theorem_5_5_4 f).1.summable.add (theorem_5_5_4 g).1.summable)
  intro n
  rw [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖ContinuousFourierTransform f n‖ - ‖ContinuousFourierTransform g n‖),
    sq_nonneg ‖ContinuousFourierTransform f n‖, sq_nonneg ‖ContinuousFourierTransform g n‖]

theorem exercise_5_5_5_real (f g : ContinuousPeriodicFunction) :
    (∫ x in (0:ℝ)..1, f.val x * conj (g.val x)).re =
      (∑' n, ContinuousFourierTransform f n * conj (ContinuousFourierTransform g n)).re := by
  rw [← continuousPeriodicInnerValue f g]
  have parts := (Complex.hasSum_iff _ _).mp (pairedSeriesSummable f g).hasSum
  exact (realPairingsSum f g).unique parts.1

abbrev RealParsevalIdentity := exercise_5_5_5_real

end

end Tao.Analysis2.Chapter05
