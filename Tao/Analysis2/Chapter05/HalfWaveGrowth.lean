import Tao.Analysis2.Chapter05.OddHalfWaves

/-! Remark 5.5.2 (PDF 121). At zero the real parts of the
coefficients all contribute positively. The nonnegative frequencies
alone dominate a fixed multiple of the harmonic partial sums. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter04 Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07

theorem partialSumAtZero (f : ℝ → ℂ) (N : ℕ) :
    fourierSum N f 0 = ∑ n ∈ frequencyBand N, FourierTransform f n := by
  rw [fourierSum,trigSumAt]
  exact Finset.sum_congr rfl fun n _ => by
    rw [character,definition_5_3_1,harmonicAtZero,mul_one]

theorem oddWaveCoefficientPositive (N : ℕ) (n : ℤ) (hn : n ∈ frequencyBand N) :
    0 ≤ (FourierTransform (oddWave N) n).re := by
  rw [oddWaveCoefficient N n hn]
  rw [inFrequencyBand] at hn
  exact add_nonneg (one_div_nonneg.mpr (halfFrequencyPositive (by omega)).le)
    (one_div_nonneg.mpr (halfFrequencyPositive (by omega)).le)

theorem oddWaveLowerBound (N k : ℕ) (hk : k ≤ N) :
    unitFrac k ≤ 2*firstSineZero * (FourierTransform (oddWave N) (N-k)).re := by
  have hp := p104_l06.1
  have ht : (N:ℤ)-k ∈ frequencyBand N := inFrequencyBand.mpr (by omega)
  rw [oddWaveCoefficient N _ ht,sub_sub_cancel]
  have hu := halfFrequencyPositive (k := (N:ℤ)+(N-k)) (by omega)
  have hv := halfFrequencyPositive (k := (k:ℤ)) (by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (one_div_nonneg.mpr hu.le)) (mul_pos two_pos hp).le)
  rw [unitFrac,mul_one_div,div_le_div_iff₀ (by positivity) hv]
  unfold halfFrequency
  push_cast
  linarith

theorem oddWaveHarmonicGrowth (N : ℕ) :
    Prefix unitFrac (N+1) ≤ 2*firstSineZero * (fourierSum N (oddWave N) 0).re := by
  let φ (k : ℕ) : ℤ := N-k
  have hin : Function.Injective φ := by
    intro i j h
    unfold φ at h
    omega
  have hs : (Finset.range (N+1)).image φ ⊆ frequencyBand N := by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_range] at hk
    unfold φ
    exact inFrequencyBand.mpr (by omega)
  rw [partialSumAtZero,Complex.re_sum]
  have ht := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun n => (FourierTransform (oddWave N) n).re)
    hs (fun n hn _ => oddWaveCoefficientPositive N n hn)
  rw [Finset.sum_image hin.injOn] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (mul_pos two_pos p104_l06.1).le)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun k hk => oddWaveLowerBound N k
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

theorem oddWaveUnbounded : ¬∃ M : ℝ, ∀ N, ‖fourierSum N (oddWave N) 0‖ ≤ M := by
  rintro ⟨M,hM⟩
  apply p190_l41.1
  apply (proposition_7_3_1 (a := unitFrac) (by intro i; unfold unitFrac; positivity)).mpr
  exact ⟨2 * firstSineZero * M,fun N => (oddWaveHarmonicGrowth N).trans
    (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (hM N))
      (mul_pos two_pos p104_l06.1).le)⟩

end

end Tao.Analysis2.Chapter05
