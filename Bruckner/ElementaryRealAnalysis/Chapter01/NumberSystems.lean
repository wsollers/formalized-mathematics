import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.PNat.Basic

/-!
# §1.2 · Counting numbers, integers and fractions (PDF 24–26)

Subtraction and exact division here ask for solutions to equations. The
library's total subtraction and Euclidean division on naturals would answer
different questions. Denominators are positive throughout.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter01

abbrev p024_l20 := ℕ+
abbrev CountingNumbers := p024_l20

theorem p024_l24 (m n : ℕ+) :
    ((m + n : ℕ+) : ℕ) = (m : ℕ) + n ∧
    ((m * n : ℕ+) : ℕ) = (m : ℕ) * n ∧
    (m < n ↔ (m : ℕ) < n) := by
  exact ⟨PNat.add_coe m n, PNat.mul_coe m n, (PNat.coe_lt_coe m n).symm⟩

abbrev CountingArithmeticAndOrder := p024_l24

theorem p025_l06 (x : ℕ+) :
    ((x : ℕ) + 5 = 7 ↔ (x : ℕ) = 2) ∧
    (5 * (x : ℕ) = 10 ↔ (x : ℕ) = 2) := by
  omega

abbrev ExactCountingAnswers := p025_l06

theorem p025_l08 :
    (¬ ∃ x : ℕ+, (x : ℕ) + 7 = 5) ∧ (¬ ∃ x : ℕ+, 10 * (x : ℕ) = 5) := by
  constructor <;> rintro ⟨x, hx⟩ <;> omega

abbrev MissingCountingAnswers := p025_l08

abbrev p025_l12 := ℤ
abbrev SignedIntegers := p025_l12

theorem p025_l16 (m n : ℕ) :
    ((m + n : ℕ) : ℤ) = (m : ℤ) + n ∧
    ((m * n : ℕ) : ℤ) = (m : ℤ) * n ∧
    ((m : ℤ) < n ↔ m < n) := by
  exact ⟨Nat.cast_add _ _, Nat.cast_mul _ _, Nat.cast_lt⟩

abbrev ArithmeticIntoIntegers := p025_l16

theorem p025_l22 (m n : ℤ) : ∃! x : ℤ, x + n = m := by
  exact ⟨m - n, sub_add_cancel m n, fun _ h => eq_sub_iff_add_eq.mpr h⟩

abbrev IntegerSubtraction := p025_l22

theorem p025_l23 :
    (∀ x : ℤ, 3 * x = -9 ↔ x = -3) ∧ (¬ ∃ x : ℤ, (-9) * x = 3) := by
  constructor
  · intro x
    omega
  · rintro ⟨x, hx⟩
    omega

abbrev ExactIntegerDivision := p025_l23

theorem p025_l28 (q : ℚ) : ∃ m : ℤ, ∃ n : ℕ+, q = (m : ℚ) / (n : ℕ) := by
  exact ⟨q.num, ⟨q.den, q.den_pos⟩, (Rat.num_div_den q).symm⟩

abbrev RationalAsFraction := p025_l28

section Fractions

variable (m a n b : ℤ) (hn : 0 < n) (hb : 0 < b)
include hn hb

theorem p026_l05 :
    (m : ℚ) / n = (a : ℚ) / b ↔ m * b = a * n := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  rw [div_eq_div_iff hn'.ne' hb'.ne']
  norm_cast

abbrev FractionEquality := p026_l05

theorem p026_l12 :
    (m : ℚ) / n + (a : ℚ) / b = ((m * b + n * a : ℤ) : ℚ) / (n * b : ℤ) := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  simpa only [Int.cast_add, Int.cast_mul] using
    div_add_div (m : ℚ) (a : ℚ) hn'.ne' hb'.ne'

abbrev FractionAddition := p026_l12

theorem p026_l18 :
    (m : ℚ) / n * ((a : ℚ) / b) = ((m * a : ℤ) : ℚ) / (n * b : ℤ) ∧
    0 < n * b := by
  exact ⟨by simpa only [Int.cast_mul] using
    div_mul_div_comm (m : ℚ) (n : ℚ) (a : ℚ) (b : ℚ), mul_pos hn hb⟩

abbrev FractionMultiplication := p026_l18

theorem p026_l22 :
    (m : ℚ) / n - (a : ℚ) / b = ((m * b - n * a : ℤ) : ℚ) / (n * b : ℤ) ∧
    (a ≠ 0 → (a : ℚ) / b ≠ 0 ∧
      (m : ℚ) / n / ((a : ℚ) / b) = ((m * b : ℤ) : ℚ) / (n * a : ℤ)) := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  constructor
  · simpa only [Int.cast_sub, Int.cast_mul] using
      div_sub_div (m : ℚ) (a : ℚ) hn'.ne' hb'.ne'
  · intro ha
    refine ⟨div_ne_zero (by exact_mod_cast ha) hb'.ne', ?_⟩
    simpa only [Int.cast_mul] using div_div_div_eq (m : ℚ) (n : ℚ) (a : ℚ) (b : ℚ)

abbrev FractionSubtractionAndDivision := p026_l22

theorem p026_l25 :
    (m : ℚ) / n < (a : ℚ) / b ↔ m * b < n * a := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  rw [div_lt_div_iff₀ hn' hb', mul_comm (a : ℚ)]
  norm_cast

abbrev FractionOrder := p026_l25

end Fractions

theorem p026_l23 (x y z : ℚ) :
    x + y + z = x + (y + z) ∧ x * y * z = x * (y * z) ∧
    x * (y + z) = x * y + x * z ∧ (x < y → x + z < y + z) ∧
    (0 < z → x < y → x * z < y * z) := by
  exact ⟨add_assoc _ _ _, mul_assoc _ _ _, mul_add _ _ _,
    fun h => add_lt_add_left h _, fun hz h => mul_lt_mul_of_pos_right h hz⟩

abbrev RationalArithmeticAndOrder := p026_l23

end Bruckner.ElementaryRealAnalysis.Chapter01
