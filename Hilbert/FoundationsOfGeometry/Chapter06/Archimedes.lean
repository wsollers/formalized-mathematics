import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Int.Cast.Lemmas

namespace Hilbert.FoundationsOfGeometry.Chapter06

variable {R : Type*} [Ring R]

theorem p074_l06 (n : ℕ) (a : R) : (n : R) * a = a * n := (Nat.cast_commute n a).eq
abbrev NaturalMultiplesOfOneAreCentral := @p074_l06

section Ordered
variable [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

-- Scale the gap first, so that a unit-width integral bracket suffices.
private theorem compareProducts (a b : R) (positive : 0 < a) : a * b ≤ b * a := by
  by_contra! reversed
  obtain ⟨n, large⟩ := exists_lt_nsmul (sub_pos.mpr reversed) a
  rw [nsmul_eq_mul, mul_sub, ← mul_assoc, p074_l06 n a, mul_assoc, ← mul_assoc (n : R) b a] at large
  obtain ⟨m, bracket⟩ := exists_floor ((n : R) * b)
  have lower : (m : R) ≤ (n : R) * b := (bracket m).mp le_rfl
  have upper : (n : R) * b < (m : R) + 1 := by
    have below : ¬ ((m + 1 : ℤ) : R) ≤ (n : R) * b :=
      fun le => (not_le_of_gt (lt_add_one m)) ((bracket _).mpr le)
    simpa only [Int.cast_add, Int.cast_one] using (lt_of_not_ge below)
  have estimate : a * ((n : R) * b) ≤ a + ((n : R) * b) * a := by
    calc
      _ ≤ a * ((m : R) + 1) := mul_le_mul_of_nonneg_left upper.le positive.le
      _ = a + (m : R) * a := by rw [mul_add, mul_one, Int.cast_comm, add_comm]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right lower positive.le)
  exact (not_lt_of_ge (sub_le_iff_le_add.mpr estimate)) large

private theorem commutePositive (a b : R) (positive : 0 < a) : a * b = b * a := by
  refine le_antisymm (compareProducts a b positive) ?_
  have opposite := compareProducts a (-b) positive
  rwa [mul_neg, neg_mul, neg_le_neg_iff] at opposite

theorem theorem_38 (a b : R) : a * b = b * a := by
  rcases lt_trichotomy a 0 with negative | zero | positive
  · have opposite := commutePositive (-a) b (neg_pos.mpr negative)
    rwa [neg_mul, mul_neg, neg_inj] at opposite
  · rw [zero, zero_mul, mul_zero]
  · exact commutePositive a b positive
abbrev ArchimedeanMultiplicationCommutes := @theorem_38

end Ordered

theorem p077_l04 [IsDomain R] {s t : R} (left : s ≠ 0) (right : t ≠ 0)
    (twist : t * s = 2 * (s * t)) : t * s ≠ s * t := by
  intro same
  have doubled : s * t + s * t = s * t + 0 := by
    rw [← two_mul, ← twist, same, add_zero]
  exact mul_ne_zero left right (add_left_cancel doubled)
abbrev TwistedGeneratorsDoNotCommute := @p077_l04

theorem p077_l06 [LinearOrder R] [IsStrictOrderedRing R] {s t : R}
    (different : t * s ≠ s * t) : ¬ Archimedean R := by
  intro arch
  letI : Archimedean R := arch
  exact different (theorem_38 t s)
abbrev NoncommutativityObstructsArchimedes := @p077_l06

end Hilbert.FoundationsOfGeometry.Chapter06
