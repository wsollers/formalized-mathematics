import Tao.Analysis2.Chapter05.SquareWaveInnerProduct

/-! PDF 115. Establish the projection property for the square
wave by computing its inner product with any finite trigonometric
sum. Every part involving the discontinuous input uses the
half-period integral. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Complex
open scoped ComplexConjugate

variable {f g : ℝ → ℂ} {M N : ℕ}

theorem waveInnerSum (N : ℕ) (c : ℤ → ℂ) :
    PeriodicInner squareWave (trigSum N c) =
      ∑ n ∈ frequencyBand N, conj (c n) * FourierTransform squareWave n := by
  have hi (n : ℤ) : Continuous (fun t => conj (c n) * conj (character n t)) :=
    continuous_const.mul (p113_l29 n).2.star
  rw [PeriodicInner,definition_5_2_1,complexIntegralValue
    (squareWaveMaskInner (periodicTrigSum N c).2)]
  simp only [trigSumAt,map_sum,map_mul]
  rw [intervalIntegral.integral_finsetSum (f := fun n t => conj (c n) * conj (character n t))
    (fun n _ => (hi n).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro n _
  rw [intervalIntegral.integral_const_mul,FourierTransform,definition_5_3_7,
    PeriodicInner,definition_5_2_1,complexIntegralValue (squareWaveMaskInner (p113_l29 n).2)]

theorem waveProjection (h : M ≤ N) (c : ℤ → ℂ) :
    PeriodicInner squareWave (trigSum M c) =
      PeriodicInner (fourierSum N squareWave) (trigSum M c) := by
  have hs := partialSumPeriodic N squareWave
  rw [waveInnerSum,lemma_5_2_5_a (periodicTrigSum M c) hs,innerTrigSum M c hs,map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [map_mul,lemma_5_2_5_a hs (p113_l29 n),starRingEnd_self_apply,
    fourierSum,corollary_5_3_6_coeff,truncated,if_pos (bandMonotone h hn)]

theorem periodicDifferenceSquare (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) :
    PeriodicNorm (f-g)^2 = PeriodicNorm f ^ 2 + PeriodicNorm g ^ 2 - 2 * (PeriodicInner f g).re := by
  have he := congrArg Complex.re (p111_l33 (subPeriodic hf hg)).2.2
  rw [innerDifferenceLeft hf hg (subPeriodic hf hg),innerDifferenceRight hf hf hg,
    innerDifferenceRight hg hf hg,lemma_5_2_5_a hf hg,(p111_l33 hf).2.2,(p111_l33 hg).2.2,
    sub_re,sub_re,sub_re,conj_re,ofReal_re,ofReal_re,ofReal_re] at he
  linarith

theorem partialWaveError (N : ℕ) :
    waveError (fourierSum N squareWave) = 1/2 - PeriodicNorm (fourierSum N squareWave) ^ 2 := by
  have hs := partialSumPeriodic N squareWave
  have he : PeriodicInner squareWave (fourierSum N squareWave) =
      PeriodicInner (fourierSum N squareWave) (fourierSum N squareWave) :=
    waveProjection le_rfl _
  rw [waveErrorExpansion hs,he,(p111_l33 hs).2.2,ofReal_re]
  ring

theorem waveProjectionBest (h : M ≤ N) (c : ℤ → ℂ) :
    waveError (fourierSum N squareWave) ≤ waveError (trigSum M c) := by
  have hs := partialSumPeriodic N squareWave
  have hp := periodicTrigSum M c
  have he := sq_nonneg (PeriodicNorm (fourierSum N squareWave - trigSum M c))
  rw [periodicDifferenceSquare hs hp] at he
  rw [partialWaveError,waveErrorExpansion hp,waveProjection h c]
  linarith

end

end Tao.Analysis2.Chapter05
