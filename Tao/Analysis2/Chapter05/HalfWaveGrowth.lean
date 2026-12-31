import Tao.Analysis2.Chapter05.OddHalfWaves

/-! Remark 5.5.2 (PDF 121). At zero the real parts of the
coefficients all contribute positively. The nonnegative frequencies
alone dominate a fixed multiple of the harmonic partial sums. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter04 Filter Topology

theorem partialSumAtZero (f : ContinuousPeriodicFunction) (N : ℕ) :
    continuousFourierSum N f 0 = ∑ n ∈ frequencyBand N, ContinuousFourierTransform f n := by
  rw [continuousFourierSum, trigSumAt]
  exact Finset.sum_congr rfl fun n _ => by
    rw [character,definition_5_3_1,harmonicAtZero,mul_one]

theorem oddWaveCoefficientPositive (N : ℕ) (n : ℤ) (inside : n ∈ frequencyBand N) :
    0 ≤ (ContinuousFourierTransform (continuousOddWave N) n).re := by
  rw [oddWaveCoefficient N n inside]
  rw [inFrequencyBand] at inside
  exact add_nonneg (one_div_nonneg.mpr (halfFrequencyPositive (by omega)).le)
    (one_div_nonneg.mpr (halfFrequencyPositive (by omega)).le)

/-- Retain the positive term with denominator (2k + 1)π at frequency
N − k. Multiplication by 2π makes it at least 1 / (k + 1). -/
theorem oddWaveLowerBound (N k : ℕ) (before : k ≤ N) :
    harmonicTerm k ≤
      2 * firstSineZero * (ContinuousFourierTransform (continuousOddWave N) (N-k)).re := by
  have positivePi := p104_l06.1
  have comparison : (N:ℤ)-k ∈ frequencyBand N := inFrequencyBand.mpr (by omega)
  rw [oddWaveCoefficient N _ comparison,sub_sub_cancel]
  have positiveLeft := halfFrequencyPositive (k := (N:ℤ)+(N-k)) (by omega)
  have positiveRight := halfFrequencyPositive (k := (k:ℤ)) (by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (one_div_nonneg.mpr positiveLeft.le)) (mul_pos two_pos positivePi).le)
  rw [harmonicTerm, ← one_div, mul_one_div,div_le_div_iff₀ (by positivity) positiveRight]
  unfold halfFrequency
  push_cast
  linarith

theorem oddWaveHarmonicGrowth (N : ℕ) :
    ∑ k ∈ Finset.range (N+1), harmonicTerm k ≤
      2 * firstSineZero * (continuousFourierSum N (continuousOddWave N) 0).re := by
  let frequency (k : ℕ) : ℤ := N-k
  have injective : Function.Injective frequency := by
    intro i j h
    unfold frequency at h
    omega
  have included : (Finset.range (N+1)).image frequency ⊆ frequencyBand N := by
    intro n inside
    obtain ⟨k,before,rfl⟩ := Finset.mem_image.mp inside
    rw [Finset.mem_range] at before
    unfold frequency
    exact inFrequencyBand.mpr (by omega)
  rw [partialSumAtZero,Complex.re_sum]
  have comparison := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun n => (ContinuousFourierTransform (continuousOddWave N) n).re)
    included (fun n inside _ => oddWaveCoefficientPositive N n inside)
  rw [Finset.sum_image injective.injOn] at comparison
  refine le_trans ?_ (mul_le_mul_of_nonneg_left comparison (mul_pos two_pos p104_l06.1).le)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun k before => oddWaveLowerBound N k
    (Nat.le_of_lt_succ (Finset.mem_range.mp before)))

/-- A uniform bound would make the increasing harmonic sums
bounded, contradicting the block estimate in Exercise 4.1.2(b). -/
theorem oddWaveUnbounded : ¬∃ M : ℝ, ∀ N, ‖continuousFourierSum N (continuousOddWave N) 0‖ ≤ M := by
  rintro ⟨M, bounded⟩
  apply harmonicDivergence
  let partialSum (n : ℕ) := ∑ k ∈ Finset.range n, harmonicTerm k
  have increasing : Monotone partialSum := by
    intro m n included
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono included)
      (fun k _ _ => (harmonicTermPositive k).le)
  have upper : BddAbove (Set.range partialSum) := by
    refine ⟨2 * firstSineZero * M, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact (increasing (Nat.le_succ N)).trans ((oddWaveHarmonicGrowth N).trans
      (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (bounded N))
        (mul_pos two_pos p104_l06.1).le))
  exact ⟨_, tendsto_atTop_ciSup increasing upper⟩

end

end Tao.Analysis2.Chapter05
