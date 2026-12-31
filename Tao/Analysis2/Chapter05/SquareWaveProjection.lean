import Tao.Analysis2.Chapter05.SquareWaveInnerProduct

/-! PDF 115. Pair the square wave with any finite expansion by
integrating on the first half-period. The partial sum has the same
pairings, so the squared error is smallest there. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Complex
open scoped ComplexConjugate

variable {M N : ℕ}

def waveProjectionSum (N : ℕ) : ContinuousPeriodicFunction := trigSumFunction N waveCoefficient

theorem waveInnerSum (N : ℕ) (c : ℤ → ℂ) :
    waveInner (trigSum N c) = ∑ n ∈ frequencyBand N, conj (c n) * waveCoefficient n := by
  have continuous (n : ℤ) : Continuous (fun t => conj (c n) * conj (character n t)) :=
    continuous_const.mul (p113_l29 n).2.star
  rw [waveInner, (squareWaveMaskInner (periodicTrigSum N c).2).value]
  simp only [trigSumAt, map_sum, map_mul]
  rw [intervalIntegral.integral_finsetSum (f := fun n t => conj (c n) * conj (character n t))
    (fun n _ => (continuous n).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro n _
  rw [intervalIntegral.integral_const_mul, waveCoefficient, waveInner,
    (squareWaveMaskInner (p113_l29 n).2).value]

private theorem reversePair (f g : ContinuousPeriodicFunction) :
    ContinuousPeriodicInner g f = conj (ContinuousPeriodicInner f g) :=
  lemma_5_2_5_a f.property g.property

private theorem selfPair (f : ContinuousPeriodicFunction) :
    ContinuousPeriodicInner f f = ((ContinuousPeriodicNorm f ^ 2 : ℝ) : ℂ) :=
  (p111_l33 f.property).2.2

theorem waveProjection (included : M ≤ N) (c : ℤ → ℂ) :
    waveInner (trigSum M c) =
      ContinuousPeriodicInner (waveProjectionSum N) (trigSumFunction M c) := by
  rw [waveInnerSum, reversePair (trigSumFunction M c), continuousInnerTrigSum, map_sum]
  apply Finset.sum_congr rfl
  intro n inside
  rw [map_mul, reversePair (waveProjectionSum N), starRingEnd_self_apply,
    waveProjectionSum, corollary_5_3_6_coeff, truncated, if_pos (bandMonotone included inside)]

theorem periodicDifferenceSquare (f g : ContinuousPeriodicFunction) :
    ContinuousPeriodicNorm (periodicDifference f g) ^ 2 =
      ContinuousPeriodicNorm f ^ 2 + ContinuousPeriodicNorm g ^ 2 -
        2 * (ContinuousPeriodicInner f g).re := by
  have expansion := congrArg Complex.re (selfPair (periodicDifference f g))
  rw [continuousInnerDifferenceLeft, reversePair (periodicDifference f g) f,
    reversePair (periodicDifference f g) g, continuousInnerDifferenceLeft,
    continuousInnerDifferenceLeft, reversePair f g, selfPair f, selfPair g] at expansion
  simp only [sub_re, conj_re, ofReal_re] at expansion
  linarith

theorem partialWaveError (N : ℕ) :
    waveError (trigSum N waveCoefficient) =
      1/2 - ContinuousPeriodicNorm (waveProjectionSum N) ^ 2 := by
  rw [waveErrorExpansion (periodicTrigSum N waveCoefficient), waveProjection le_rfl,
    ← show waveProjectionSum N = trigSumFunction N waveCoefficient from rfl,
    selfPair, ofReal_re]
  change 1/2 + ContinuousPeriodicNorm (waveProjectionSum N) ^ 2 -
    2 * ContinuousPeriodicNorm (waveProjectionSum N) ^ 2 = _
  ring

theorem waveProjectionBest (included : M ≤ N) (c : ℤ → ℂ) :
    waveError (trigSum N waveCoefficient) ≤ waveError (trigSum M c) := by
  have nonnegative :=
    sq_nonneg (ContinuousPeriodicNorm (periodicDifference (waveProjectionSum N) (trigSumFunction M c)))
  rw [periodicDifferenceSquare] at nonnegative
  rw [partialWaveError, waveErrorExpansion (periodicTrigSum M c), waveProjection included c]
  change _ ≤ 1/2 + ContinuousPeriodicNorm (trigSumFunction M c) ^ 2 -
    2 * (ContinuousPeriodicInner (waveProjectionSum N) (trigSumFunction M c)).re
  linarith

end

end Tao.Analysis2.Chapter05
