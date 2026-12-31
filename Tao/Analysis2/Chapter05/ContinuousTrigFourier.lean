import Tao.Analysis2.Chapter05.TrigPolynomialExamples
import Tao.Analysis2.Chapter05.ContinuousAbsoluteFourier

/-! Exercise 5.5.1 (PDF 123). Split the exponential into cosine
and sine and pair each positive frequency with its opposite. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter03 Complex Filter Topology

def cosineCoefficient (f : ℝ → ℂ) (n : ℕ) :=
  2 * complexDarbouxIntegral 0 1 (fun t => f t * cosineWave n t)

def sineCoefficient (f : ℝ → ℂ) (n : ℕ) :=
  2 * complexDarbouxIntegral 0 1 (fun t => f t * sineWave n t)

/-- Expand each of the two characters in the coefficient integrals.
The sine term changes sign when the frequency is reversed. -/
theorem continuousTrigCoefficients (f : ContinuousPeriodicFunction) (n : ℕ) :
    ContinuousFourierTransform f n =
      (cosineCoefficient f.val n - I * sineCoefficient f.val n) / 2 ∧
    ContinuousFourierTransform f (-n) =
      (cosineCoefficient f.val n + I * sineCoefficient f.val n) / 2 := by
  have cosine : Continuous (fun t => f.val t * cosineWave n t) := by
    simpa using! f.property.2.mul (p109_l17 n).2.1.2
  have sine : Continuous (fun t => f.val t * sineWave n t) := by
    simpa using! f.property.2.mul (p109_l17 n).1.2
  have cosineArea := continuousComplexArea zero_le_one cosine
  have sineArea := continuousComplexArea zero_le_one sine
  have positive := fourierCharacterArea f n
  have negative := fourierCharacterArea f (-n)
  have subtract (t : ℝ) : f.val t * character (-n) t =
      f.val t * cosineWave n t + (-I) * (f.val t * sineWave n t) := by
    rw [oppositeCharacterFormula, Int.cast_natCast]
    ring
  have add (t : ℝ) : f.val t * character n t =
      f.val t * cosineWave n t + I * (f.val t * sineWave n t) := by
    rw [characterFormula, Int.cast_natCast]
    ring
  simp_rw [subtract] at positive
  simp_rw [neg_neg, add] at negative
  rw [cosineCoefficient, sineCoefficient, cosineArea.value, sineArea.value,
    positive.unique (cosineArea.add (sineArea.scale (-I))),
    negative.unique (cosineArea.add (sineArea.scale I))]
  constructor <;> ring

theorem trigPair (f : ContinuousPeriodicFunction) (n : ℕ) (x : ℝ) :
    ContinuousFourierTransform f n * character n x +
      ContinuousFourierTransform f (-n) * character (-n) x =
    cosineCoefficient f.val n * cosineWave n x + sineCoefficient f.val n * sineWave n x := by
  rw [(continuousTrigCoefficients f n).1, (continuousTrigCoefficients f n).2,
    oppositeCharacterFormula, characterFormula, Int.cast_natCast]
  linear_combination -sineCoefficient f.val n * sineWave n x * I_sq

def trigFourierSum (N : ℕ) (f : ℝ → ℂ) (x : ℝ) :=
  cosineCoefficient f 0 / 2 + ∑ k ∈ Finset.range N,
    (cosineCoefficient f (k+1) * cosineWave (k+1) x + sineCoefficient f (k+1) * sineWave (k+1) x)

theorem splitFrequencyBand {A : Type*} [AddCommMonoid A] (u : ℤ → A) (N : ℕ) :
    ∑ n ∈ frequencyBand N, u n = u 0 + ∑ k ∈ Finset.range N, (u (k+1) + u (-((k:ℤ)+1))) := by
  induction N with
  | zero => simp [frequencyBand]
  | succ N ih =>
    have he : frequencyBand (N+1) =
        insert (-((N:ℤ)+1)) (insert ((N:ℤ)+1) (frequencyBand N)) := by
      ext n
      simp only [inFrequencyBand,Finset.mem_insert]
      omega
    have hl : -((N:ℤ)+1) ∉ insert ((N:ℤ)+1) (frequencyBand N) := by
      simp only [Finset.mem_insert,inFrequencyBand]
      omega
    have hr : (N:ℤ)+1 ∉ frequencyBand N := by rw [inFrequencyBand]; omega
    rw [he,Finset.sum_insert hl,Finset.sum_insert hr,ih,Finset.sum_range_succ]
    ac_rfl

/-- The zero coefficient occurs once, while each positive
frequency is combined with its negative counterpart. -/
theorem continuousTrigPartialSums (f : ContinuousPeriodicFunction) (N : ℕ) :
    trigFourierSum N f.val = continuousFourierSum N f := by
  funext x
  rw [trigFourierSum, continuousFourierSum, trigSumAt, splitFrequencyBand]
  congr 1
  · have constant := continuousTrigCoefficients f 0
    rw [Nat.cast_zero, neg_zero] at constant
    rw [characterZero, Pi.one_apply, mul_one]
    linear_combination -(constant.1 + constant.2)/2
  · apply Finset.sum_congr rfl
    intro k _
    simpa only [Nat.cast_add, Nat.cast_one] using (trigPair f (k+1) x).symm

def trigPartialMap (f : ContinuousPeriodicFunction) (N : ℕ) : PeriodicMap :=
  asPeriodic (f := trigFourierSum N f.val) (by
    rw [continuousTrigPartialSums]
    exact periodicTrigSum _ _)

/-- Exercise 5.5.1(a). Apply the Fourier theorem to the identical
sequence of symmetric exponential sums. -/
theorem exercise_5_5_1_a (f : ContinuousPeriodicFunction) :
    Chapter01.ConvergesIn MeanSquareDistance 1 (trigPartialMap f) (asPeriodic f.property) := by
  have same : trigPartialMap f = continuousPartialFourierMap f := by
    funext N
    exact Subtype.ext (Subtype.ext (continuousTrigPartialSums f N))
  rw [same]
  exact theorem_5_5_1 f

abbrev TrigFourierMeanSquareConvergence := exercise_5_5_1_a

/-- Exercise 5.5.1(b), PDF 123. Restore the single term at zero,
then use the two coefficient formulas for the two signs of n.
Theorem 5.5.3 gives uniform convergence of the paired sums. -/
theorem exercise_5_5_1_b {f : ℝ → ℂ} (periodic : ContinuousPeriodic f)
    (cosineTail : Summable (fun k : ℕ => ‖cosineCoefficient f (k+1)‖))
    (sineTail : Summable (fun k : ℕ => ‖sineCoefficient f (k+1)‖)) :
    UniformLimitIn dist (fun N => trigFourierSum N f) f := by
  let input : ContinuousPeriodicFunction := ⟨f, periodic⟩
  have cosine : Summable (cosineCoefficient f) :=
    summable_norm_iff.mp ((summable_nat_add_iff 1).mp cosineTail)
  have sine : Summable (sineCoefficient f) :=
    summable_norm_iff.mp ((summable_nat_add_iff 1).mp sineTail)
  have coefficients : Summable (ContinuousFourierTransform input) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · simp_rw [fun n => (continuousTrigCoefficients input n).1]
      exact (cosine.sub (sine.mul_left I)).div_const 2
    · simp_rw [fun n => (continuousTrigCoefficients input n).2]
      exact (cosine.add (sine.mul_left I)).div_const 2
  change UniformLimitIn dist (fun N => trigFourierSum N input.val) input.val
  simp_rw [continuousTrigPartialSums]
  exact theorem_5_5_3 input coefficients.norm

abbrev TrigFourierUniformConvergence := @exercise_5_5_1_b

end

end Tao.Analysis2.Chapter05
