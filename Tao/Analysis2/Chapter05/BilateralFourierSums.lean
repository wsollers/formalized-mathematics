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

open Chapter01 Chapter03 Filter Topology

/-- The Cauchy estimate of the M-test, using the two tails together.
Both cutoffs can vary independently once the majorant sums are close. -/
theorem trigSumsUniformlyCauchy (coefficients : ℤ → ℂ)
    (absolute : Summable (fun n => ‖coefficients n‖)) :
    CauchyIn PeriodicDistance (partialTrigMap coefficients) := by
  have majorants : CauchySeq (absoluteCoefficientSum coefficients) :=
    (symmetricHasSum absolute.hasSum).cauchySeq
  intro ε positive
  obtain ⟨K, close⟩ := Metric.cauchySeq_iff.mp majorants ε positive
  have ordered (m n : ℕ) (largeM : K ≤ m) (largeN : K ≤ n) (included : m ≤ n) :
      PeriodicDistance (partialTrigMap coefficients n) (partialTrigMap coefficients m) < ε := by
    have small := close n largeN m largeM
    rw [Real.dist_eq] at small
    exact (p121_l31 coefficients included).trans_lt ((le_abs_self _).trans_lt small)
  refine ⟨K, fun m largeM n largeN => ?_⟩
  rcases le_total n m with included | included
  · exact ordered n m largeN largeM included
  · rw [exercise_5_1_3.1.symm]
    exact ordered m n largeM largeN included

/-- PDF 121, lines 28–43. Complete the partial sums in the uniform
metric. Lemma 5.1.5(iii) makes their limit continuous and periodic.
The displayed norm has the limit function as its first argument. -/
theorem p121_l28 (coefficients : ℤ → ℂ) (absolute : Summable (fun n => ‖coefficients n‖)) :
    ∃ F : PeriodicMap, UniformLimitIn dist (fun N => trigSum N coefficients) (values F) ∧
      Tendsto (fun N => PeriodicSup (values F - trigSum N coefficients)) atTop (𝓝 0) := by
  let sums := fun N => (partialTrigMap coefficients N).val
  have complete := boundedFunctionsComplete ℝ (distLaws ℂ) (completeBridge.mpr p099_l44.1)
  obtain ⟨limit, converges⟩ := complete sums (trigSumsUniformlyCauchy coefficients absolute)
  have fromOne : ConvergesIn (UniformDistance dist) 1 sums limit := by
    intro ε positive
    obtain ⟨N, _, close⟩ := converges ε positive
    exact ⟨N+1, by omega, fun n large => close n (by omega)⟩
  have uniform : UniformLimitIn dist (fun N => trigSum N coefficients) limit.val :=
    (proposition_3_4_4 (distLaws ℂ) sums limit).mp fromOne
  let F : PeriodicMap :=
    ⟨limit, lemma_5_1_5_c (fun N _ => periodicTrigSum N coefficients) uniform⟩
  refine ⟨F, uniform, ?_⟩
  have distances := (p053_l03 exercise_5_1_3.1 (partialTrigMap coefficients) F).1.mp fromOne
  simp_rw [exercise_5_1_3.1.symm _ F, p109_l35] at distances
  exact distances

abbrev BilateralFourierMTest := p121_l28

end

end Tao.Analysis2.Chapter05
