import Halmos.NaiveSetTheory.Section12.Peano
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Basic

/-! Natural arithmetic and order, with the membership interpretation retained. -/
namespace Halmos.NaiveSetTheory.Section13
open Section11

abbrev prose_candidate_P058L008 := Nat.add
abbrev NaturalAddition := prose_candidate_P058L008
theorem AdditionRecursionBridge (m n : ℕ) : m + 0 = m ∧ m + (n + 1) = (m + n) + 1 :=
  ⟨Nat.add_zero m, Nat.add_succ m n⟩

theorem theorem_P058L011 (k m n : ℕ) : (k + m) + n = k + (m + n) := Nat.add_assoc k m n
abbrev NaturalAdditionAssociative := theorem_P058L011
theorem theorem_P058L036 (m n : ℕ) : m + n = n + m := Nat.add_comm m n
abbrev NaturalAdditionCommutative := theorem_P058L036
theorem prose_candidate_P058L039 (n : ℕ) : 0 + n = n := Nat.zero_add n
abbrev ZeroAddNatural := prose_candidate_P058L039
theorem theorem_P058L040 (m n : ℕ) : (m + 1) + n = (m + n) + 1 := Nat.succ_add m n
abbrev SuccessorAddNatural := theorem_P058L040

abbrev prose_candidate_P058L048 := Nat.mul
abbrev NaturalMultiplication := prose_candidate_P058L048
theorem MultiplicationRecursionBridge (m n : ℕ) : m * 0 = 0 ∧ m * (n + 1) = m * n + m :=
  ⟨Nat.mul_zero m, Nat.mul_succ m n⟩
theorem theorem_P058L049 (k m n : ℕ) : (k * m) * n = k * (m * n) := Nat.mul_assoc k m n
abbrev NaturalMultiplicationAssociative := theorem_P058L049
theorem theorem_P058L049O02 (m n : ℕ) : m * n = n * m := Nat.mul_comm m n
abbrev NaturalMultiplicationCommutative := theorem_P058L049O02
theorem theorem_P059L007 (k m n : ℕ) : k * (m + n) = k * m + k * n := Nat.mul_add k m n
abbrev NaturalMultiplicationDistributes := theorem_P059L007

abbrev prose_candidate_P059L013 := Nat.pow
abbrev NaturalPower := prose_candidate_P059L013
theorem PowerRecursionBridge (m n : ℕ) : m ^ 0 = 1 ∧ m ^ (n + 1) = m ^ n * m :=
  ⟨pow_zero m, pow_succ m n⟩
theorem exercise_P059L014 (a b c : ℕ) :
    a ^ 0 = 1 ∧ a ^ (b + 1) = a ^ b * a ∧ 1 ^ b = 1 ∧ a ^ 1 = a ∧
    (0 < b → 0 ^ b = 0) ∧ a ^ (b + c) = a ^ b * a ^ c ∧
    (a * b) ^ c = a ^ c * b ^ c ∧ (a ^ b) ^ c = a ^ (b * c) :=
  ⟨pow_zero a, pow_succ a b, one_pow b, pow_one a,
    fun h => zero_pow (Nat.ne_of_gt h), pow_add a b c, mul_pow a b c, (pow_mul a b c).symm⟩
abbrev NaturalPowerLawsQuery := exercise_P059L014

abbrev prose_candidate_P059L018 (m n : ℕ) := Relation.SymmGen (· ≤ ·) m n
abbrev ComparableNaturals := prose_candidate_P059L018
theorem NaturalMembershipBridge (m n : ℕ) :
    (FiniteNumeralNotation m : ZFSet) ∈ FiniteNumeralNotation n ↔ m < n := by
  simp [FiniteNumeralNotation, Section11.prose_candidate_P052L021]
theorem ComparableNaturalsBridge (m n : ℕ) : ComparableNaturals m n ↔
    (FiniteNumeralNotation m : ZFSet) ∈ FiniteNumeralNotation n ∨ m = n ∨
      (FiniteNumeralNotation n : ZFSet) ∈ FiniteNumeralNotation m := by
  simp only [NaturalMembershipBridge]
  change (m ≤ n ∨ n ≤ m) ↔ _
  omega
theorem theorem_P059L019 (m n : ℕ) : ComparableNaturals m n := le_total m n
abbrev NaturalsComparable := theorem_P059L019
theorem theorem_P059L039 (m n : ℕ) :
    (m < n ∧ m ≠ n ∧ ¬ n < m) ∨ (m = n ∧ ¬ m < n ∧ ¬ n < m) ∨
    (n < m ∧ m ≠ n ∧ ¬ m < n) := by omega
abbrev NaturalTrichotomy := theorem_P059L039
theorem theorem_P060L009 (m n : ℕ) :
    (FiniteNumeralNotation m : ZFSet) ∈ FiniteNumeralNotation n ↔
      FiniteNumeralNotation m ⊂ FiniteNumeralNotation n := by
  rw [NaturalMembershipBridge]
  conv_rhs => rw [ssubset_iff_subset_not_subset]
  simp only [FiniteNumeralNotation, Section11.prose_candidate_P052L021,
    Ordinal.toZFSet_subset_toZFSet_iff, Nat.cast_le]
  omega
abbrev NaturalMembershipIffProperSubset := theorem_P060L009
abbrev definition_P060L012 : ℕ → ℕ → Prop := (· < ·)
abbrev NaturalLess := definition_P060L012
abbrev prose_candidate_P060L013 : ℕ → ℕ → Prop := (· ≤ ·)
abbrev NaturalLessEqual := prose_candidate_P060L013
theorem NaturalLessEqualBridge (m n : ℕ) : m ≤ n ↔ m < n ∨ m = n := le_iff_lt_or_eq
theorem theorem_P060L014 (n : ℕ) : n ≤ n := le_rfl
abbrev NaturalLessEqualReflexive := theorem_P060L014
theorem theorem_P060L015 (n : ℕ) : ¬ n < n := lt_irrefl n
abbrev NaturalLessIrreflexive := theorem_P060L015
theorem theorem_P060L015O02 :
    ((0 : ℕ) < 1 ∧ ¬ (1 : ℕ) < 0) ∧ ((0 : ℕ) ≤ 1 ∧ ¬ (1 : ℕ) ≤ 0) := by omega
abbrev NaturalOrdersNotSymmetric := theorem_P060L015O02
theorem theorem_P060L015O03 {k m n : ℕ} (h : k < m) (h' : m < n) : k < n := lt_trans h h'
abbrev NaturalLessTransitive := @theorem_P060L015O03
theorem theorem_P060L015O04 {k m n : ℕ} (h : k ≤ m) (h' : m ≤ n) : k ≤ n := le_trans h h'
abbrev NaturalLessEqualTransitive := @theorem_P060L015O04
theorem theorem_P060L016 {m n : ℕ} (h : m ≤ n) (h' : n ≤ m) : m = n := le_antisymm h h'
abbrev NaturalLessEqualAntisymmetric := @theorem_P060L016
theorem exercise_P060L020 {m n : ℕ} (k : ℕ) (h : m < n) : m + k < n + k := Nat.add_lt_add_right h k
abbrev NaturalAdditionStrictMonotone := @exercise_P060L020
theorem prose_candidate_P060L022 {m n k : ℕ} (h : m < n) (hk : k ≠ 0) : m * k < n * k :=
  Nat.mul_lt_mul_of_pos_right h (Nat.pos_of_ne_zero hk)
abbrev NaturalMultiplicationStrictMonotone := @prose_candidate_P060L022
theorem exercise_P060L022O02 (E : Set ℕ) (h : E.Nonempty) : ∃ k ∈ E, ∀ m ∈ E, k ≤ m := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hm => Nat.find_min' h hm⟩
abbrev NonemptyNaturalsHaveLeast := exercise_P060L022O02

end Halmos.NaiveSetTheory.Section13
