import Tao.Analysis2.Chapter04.ArctangentEndpoint
import Mathlib.Analysis.Real.Pi.Bounds

/-! Exercise 4.7.9 (PDF 105). Apply the alternating series test,
then Abel's theorem at the squared argument. Bracket the endpoint by
a pair of adjacent partial sums to get the two strict bounds. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter

theorem oddCoefficientSigned (n : ℕ) : oddCoefficient n = (-1)^n * oddReciprocal n := by
  simp [oddCoefficient, oddReciprocal, div_eq_mul_inv]

/-- After an even number of terms the next pair has nonnegative sum.
After an odd number the next pair has nonpositive sum. -/
theorem exercise_4_7_9_bounds : 4 - 4/3 < firstSineZero ∧ firstSineZero < 4 := by
  let partialSum (N : ℕ) := ∑ n ∈ Finset.range N, oddCoefficient n
  have pair (n : ℕ) : partialSum (n+2) = partialSum n +
      (-1)^n * (oddReciprocal n - oddReciprocal (n+1)) := by
    unfold partialSum
    rw [Finset.sum_range_succ, Finset.sum_range_succ, oddCoefficientSigned,
      oddCoefficientSigned, pow_succ]
    ring
  have evenSign (n : ℕ) : (-1 : ℝ)^(2*n) = 1 := by rw [pow_mul]; norm_num
  have increasing : Monotone (fun n => partialSum (2*n)) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Nat.mul_succ, pair, evenSign, one_mul]
    exact le_add_of_nonneg_right (sub_nonneg.mpr (oddReciprocalAntitone (Nat.le_succ _)))
  have decreasing : Antitone (fun n => partialSum (2*n+1)) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega, pair, pow_succ, evenSign, one_mul, neg_one_mul]
    exact add_le_of_nonpos_right (neg_nonpos.mpr (sub_nonneg.mpr
      (oddReciprocalAntitone (Nat.le_succ _))))
  have evenIndices : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by omega) tendsto_id
  have oddIndices : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp evenIndices
  have lower : partialSum (2*2) ≤ firstSineZero/4 :=
    ge_of_tendsto (exercise_4_7_9.1.comp evenIndices)
      ((eventually_ge_atTop 2).mono fun n large => increasing large)
  have upper : firstSineZero/4 ≤ partialSum (2*1+1) :=
    le_of_tendsto (exercise_4_7_9.1.comp oddIndices)
      ((eventually_ge_atTop 1).mono fun n large => decreasing large)
  norm_num [partialSum, Finset.sum_range_succ, oddCoefficient] at lower upper
  exact ⟨by linarith, by linarith⟩

abbrev StrictPiBounds := exercise_4_7_9_bounds

theorem p105_l44 : 3.1415926 < firstSineZero ∧ firstSineZero < 3.1415927 := by
  rw [firstSineZeroBridge]
  exact ⟨by linarith [Real.pi_gt_d20],by linarith [Real.pi_lt_d20]⟩

abbrev PrintedPiDecimal := p105_l44

end

end Tao.Analysis2.Chapter04
