import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Int.Defs

noncomputable section

namespace Lang.UndergraduateAlgebra.Appendix

theorem p389_l18 (x : ℤ) : (∃ n : ℕ, x = n) ∨ (∃ n : ℕ, n ≠ 0 ∧ x = -(n : ℤ)) := by
  cases x with
  | ofNat n => exact Or.inl ⟨n, rfl⟩
  | negSucc n => exact Or.inr ⟨n.succ, Nat.succ_ne_zero n, rfl⟩
abbrev IntegerRepresentatives := @p389_l18

theorem p389_l22 (m n : ℕ) : ((m + n : ℕ) : ℤ) = (m : ℤ) + n := Nat.cast_add m n
abbrev AdditionExtendsNaturals := @p389_l22

theorem p389_l23 (x : ℤ) : 0 + x = x ∧ x + 0 = x := ⟨zero_add x, add_zero x⟩
abbrev IntegerAdditiveIdentity := @p389_l23

theorem p389_l27_a {m n k : ℕ} (h : m = n + k) : (m : ℤ) + -(n : ℤ) = k ∧ -(n : ℤ) + m = k := by
  omega
abbrev AddSmallerNegative := @p389_l27_a

theorem p389_l31_b {m n k : ℕ} (h : m = n + k) : -(m : ℤ) + n = -(k : ℤ) ∧ (n : ℤ) + -(m : ℤ) = -(k : ℤ) := by
  omega
abbrev AddLargerNegative := @p389_l31_b

theorem p389_l32_c (m n : ℕ) : -(m : ℤ) + -(n : ℤ) = -((m + n : ℕ) : ℤ) := by omega
abbrev AddTwoNegatives := @p389_l32_c

theorem p389_l33 (m n : ℕ) : (∃ k, m = n + k) ∨ (∃ k, n = m + k) :=
  (Nat.le_total n m).imp Nat.exists_eq_add_of_le Nat.exists_eq_add_of_le
abbrev ExhaustMixedSums := @p389_l33

theorem p389_l35 (x y z : ℤ) : (x + y) + z = x + (y + z) ∧ x + y = y + x ∧ -x + x = 0 :=
  ⟨add_assoc x y z, add_comm x y, neg_add_cancel x⟩
abbrev IntegerAdditiveGroup := @p389_l35

theorem p389_l36 (m n : ℕ) : ((m * n : ℕ) : ℤ) = (m : ℤ) * n := Nat.cast_mul m n
abbrev MultiplicationExtendsNaturals := @p389_l36

theorem p389_l37 (x : ℤ) : 0 * x = 0 ∧ x * 0 = 0 := ⟨zero_mul x, mul_zero x⟩
abbrev AbsorbingIntegerZero := @p389_l37

theorem p389_l38 (m n : ℤ) : -m * n = -(m * n) ∧ n * -m = -(m * n) :=
  ⟨neg_mul m n, (mul_comm n (-m)).trans (neg_mul m n)⟩
abbrev OneNegativeFactor := @p389_l38

theorem p389_l40 (m n : ℤ) : -m * -n = m * n := neg_mul_neg m n
abbrev TwoNegativeFactors := @p389_l40

theorem p390_l04 (x y z : ℤ) : IsDomain ℤ ∧ x * y = y * x ∧ (x * y) * z = x * (y * z) ∧
    1 * x = x ∧ x * (y + z) = x * y + x * z :=
  ⟨inferInstance, mul_comm x y, mul_assoc x y z, one_mul x, mul_add x y z⟩
abbrev IntegerDomain := @p390_l04

theorem p390_l07 : IsStrictOrderedRing ℤ ∧ ∀ x : ℤ, 0 < x ↔ ∃ n : ℕ, n ≠ 0 ∧ x = n := by
  refine ⟨inferInstance, fun x => ⟨fun hx => ⟨x.toNat, by omega, by omega⟩, ?_⟩⟩
  rintro ⟨n, hn, rfl⟩
  omega
abbrev OrderedIntegerRing := @p390_l07

end Lang.UndergraduateAlgebra.Appendix
