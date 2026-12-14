import Tao.Analysis1.Chapter02.Division
import Tao.Analysis1.Chapter04.RationalOrder
import Mathlib.Data.Rat.Floor

/-! §4.4. Locate the integer part using natural division, before identifying it
with Mathlib's floor. A negative numerator with remainder needs a correction. -/

namespace Tao.Analysis1.Chapter04

theorem p107_l38 (m n : ℤ) : (m : ℚ) < n ↔ m < n := Int.cast_lt

abbrev RationalLineOrdersIntegers := p107_l38

theorem exercise_4_4_1_division (p : ℤ) (q : ℕ) (hq : 0 < q) :
    ∃ n : ℤ, n*q ≤ p ∧ p < (n+1)*q := by
  obtain ⟨m, r, _, hr, hm⟩ := Chapter02.EuclideanDivision p.natAbs q hq.ne'
  have e : (p.natAbs : ℤ) = (m : ℤ) * q + r := by exact_mod_cast hm
  by_cases hp : 0 ≤ p
  · refine ⟨m, ?_⟩
    rw [Int.natCast_natAbs, abs_of_nonneg hp] at e
    rw [add_mul, one_mul]
    omega
  · rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hp)] at e
    by_cases h : r = 0
    · refine ⟨-(m : ℤ), ?_⟩
      rw [add_mul, one_mul, neg_mul]
      omega
    · refine ⟨-(m : ℤ)-1, ?_⟩
      rw [sub_add_cancel, sub_mul, one_mul, neg_mul]
      omega

abbrev SignedDivisionBounds := exercise_4_4_1_division

theorem proposition_4_4_1_exists (x : ℚ) : ∃ n : ℤ, (n : ℚ) ≤ x ∧ x < (n : ℚ)+1 := by
  obtain ⟨n, lo, hi⟩ := SignedDivisionBounds x.num x.den x.pos
  have hd : (0 : ℚ) < x.den := Nat.cast_pos.mpr x.pos
  refine ⟨n, ?_⟩
  rw [← Rat.num_div_den x, le_div_iff₀ hd, div_lt_iff₀ hd]
  exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩

abbrev IntegerPartExists := proposition_4_4_1_exists

theorem proposition_4_4_1_unique (x : ℚ) : ∃! n : ℤ, (n : ℚ) ≤ x ∧ x < (n : ℚ)+1 := by
  obtain ⟨n, lo, hi⟩ := IntegerPartExists x
  refine ⟨n, ⟨lo, hi⟩, ?_⟩
  rintro m ⟨l, u⟩
  have a : m < n+1 := by exact_mod_cast l.trans_lt hi
  have b : n < m+1 := by exact_mod_cast lo.trans_lt u
  omega

abbrev UniqueIntegerPart := proposition_4_4_1_unique

theorem proposition_4_4_1_bound (x : ℚ) : ∃ N : ℕ, x < N := by
  obtain ⟨n, _, hi⟩ := IntegerPartExists x
  have h : n+1 ≤ ((n+1).toNat : ℤ) := by omega
  exact ⟨(n+1).toNat, hi.trans_le (by exact_mod_cast h)⟩

abbrev NaturalAboveRational := proposition_4_4_1_bound

theorem p108_l08 : ¬ ∃ x : ℚ, ∀ n : ℕ, (n : ℚ) < x := by
  rintro ⟨x, h⟩
  obtain ⟨n, hn⟩ := NaturalAboveRational x
  exact hn.not_gt (h n)

abbrev NoRationalBeyondNaturals := p108_l08

theorem exercise_4_4_1 (x : ℚ) :
    (∃! n : ℤ, (n : ℚ) ≤ x ∧ x < (n : ℚ)+1) ∧ ∃ N : ℕ, x < N :=
  ⟨UniqueIntegerPart x, NaturalAboveRational x⟩

abbrev IntegerPartAndNaturalBound := exercise_4_4_1

abbrev remark_4_4_2 (x : ℚ) : ℤ := ⌊x⌋

abbrev IntegerPart := remark_4_4_2

theorem remark_4_4_2_iff (x : ℚ) (n : ℤ) :
    IntegerPart x = n ↔ (n : ℚ) ≤ x ∧ x < (n : ℚ)+1 := Int.floor_eq_iff

abbrev IntegerPartCriterion := remark_4_4_2_iff

theorem p108_l18 (x y : ℚ) (h : x < y) :
    x/2 < y/2 ∧ x < (x+y)/2 ∧ (x+y)/2 < y := by
  have k : x/2 < y/2 := div_lt_div_of_pos_right h (by norm_num)
  exact ⟨k, by linarith only [RationalOrderTranslation _ _ (x/2) k],
    by linarith only [RationalOrderTranslation _ _ (y/2) k]⟩

abbrev RationalMidpointBounds := p108_l18

theorem proposition_4_4_3 (x y : ℚ) (h : x < y) : ∃ z : ℚ, x < z ∧ z < y :=
  ⟨(x+y)/2, (RationalMidpointBounds x y h).2⟩

abbrev RationalDensity := proposition_4_4_3

end Tao.Analysis1.Chapter04
