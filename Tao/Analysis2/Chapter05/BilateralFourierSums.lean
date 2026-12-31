import Tao.Analysis2.Chapter05.SymmetricFrequencySums
import Tao.Analysis2.Chapter05.PolynomialFourierSeries

/-! PDF 121, proof of Theorem 5.5.3. Split the terms outside
the smaller frequency band into the two tails of the series.
The M-test estimate depends only on the coefficients. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter04

def partialTrigMap (coefficients : ℤ → ℂ) (N : ℕ) : PeriodicMap :=
  asPeriodic (periodicTrigSum N coefficients)

def absoluteCoefficientSum (coefficients : ℤ → ℂ) (N : ℕ) : ℝ :=
  ∑ n ∈ frequencyBand N, ‖coefficients n‖

private theorem trigTailBound (coefficients : ℤ → ℂ) (x : ℝ) (tail : Finset ℤ) :
    ‖∑ n ∈ tail, coefficients n * character n x‖ ≤ ∑ n ∈ tail, ‖coefficients n‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n _
  rw [norm_mul, character, definition_5_3_1, harmonic, imaginaryExp, normImaginaryExp, mul_one]

/-- The negative and positive tails each contribute at most the
corresponding absolute sum, uniformly in the argument. -/
theorem p121_l31 (coefficients : ℤ → ℂ) {N M : ℕ} (included : N ≤ M) :
    PeriodicDistance (partialTrigMap coefficients M) (partialTrigMap coefficients N) ≤
      absoluteCoefficientSum coefficients M - absoluteCoefficientSum coefficients N := by
  rw [p109_l35]
  change PeriodicSup (trigSum M coefficients - trigSum N coefficients) ≤ _
  apply periodicSupLe
  intro x
  rw [Pi.sub_apply, trigSumAt, trigSumAt, absoluteCoefficientSum, absoluteCoefficientSum,
    ← Finset.sum_sdiff_eq_sub (bandMonotone included),
    ← Finset.sum_sdiff_eq_sub (bandMonotone included),
    ← Finset.sum_filter_add_sum_filter_not _ (fun n : ℤ => n < 0)
      (fun n => coefficients n * character n x),
    ← Finset.sum_filter_add_sum_filter_not _ (fun n : ℤ => n < 0) (fun n => ‖coefficients n‖)]
  exact (norm_add_le _ _).trans
    (add_le_add (trigTailBound coefficients x _) (trigTailBound coefficients x _))

abbrev BilateralFourierTailBound := @p121_l31

theorem continuousFourierTailBound (f : ContinuousPeriodicFunction) {N M : ℕ}
    (included : N ≤ M) :
    PeriodicDistance (continuousPartialFourierMap f M) (continuousPartialFourierMap f N) ≤
      absoluteCoefficientSum (ContinuousFourierTransform f) M -
        absoluteCoefficientSum (ContinuousFourierTransform f) N :=
  p121_l31 (ContinuousFourierTransform f) included

end

end Tao.Analysis2.Chapter05
