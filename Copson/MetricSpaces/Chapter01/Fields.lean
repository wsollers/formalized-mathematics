import Mathlib.Algebra.Order.CompleteField
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Set
open scoped ConditionallyCompleteLinearOrderedField
namespace Copson.MetricSpaces.Chapter01

section Fields
variable {K : Type*} [Field K]

abbrev p016_l35 (carrier : Type*) := Field carrier
abbrev FieldStructure := p016_l35

theorem p017_l02 (a b : K) : (∃! sum : K, sum = a + b) ∧ (∃! product : K, product = a * b) :=
  ⟨⟨_, rfl, fun _ equal => equal⟩, ⟨_, rfl, fun _ equal => equal⟩⟩
abbrev FieldOperationsTotal := @p017_l02

theorem p017_l06 (a b : K) : a + b = b + a ∧ a * b = b * a :=
  ⟨add_comm _ _, mul_comm _ _⟩
abbrev FieldCommutativity := @p017_l06

theorem p017_l08 (a b c : K) : a + b + c = a + (b + c) ∧ a * b * c = a * (b * c) :=
  ⟨add_assoc _ _ _, mul_assoc _ _ _⟩
abbrev FieldAssociativity := @p017_l08

theorem p017_l10 (K : Type*) [Field K] :
    (0 : K) ≠ 1 ∧ (∃! zero : K, ∀ a, a + zero = a) ∧ (∃! one : K, ∀ a, a * one = a) :=
  ⟨zero_ne_one, ⟨0, add_zero, fun z neutral => by simpa using neutral 0⟩,
    ⟨1, mul_one, fun u neutral => by simpa using neutral 1⟩⟩
abbrev DistinctUniqueIdentities := @p017_l10

theorem p017_l13 (a : K) :
    (∃! opposite, a + opposite = 0) ∧ (a ≠ 0 → ∃! reciprocal, a * reciprocal = 1) := by
  refine ⟨⟨-a, add_neg_cancel a, fun _ inverse =>
    add_left_cancel (inverse.trans (add_neg_cancel a).symm)⟩, fun nonzero => ?_⟩
  exact ⟨a⁻¹, mul_inv_cancel₀ nonzero, fun _ inverse =>
    mul_left_cancel₀ nonzero (inverse.trans (mul_inv_cancel₀ nonzero).symm)⟩
abbrev UniqueInverses := @p017_l13

theorem p017_l18 (a b c : K) : a * (b + c) = a * b + a * c := mul_add _ _ _
abbrev FieldDistributivity := @p017_l18

theorem p017_l20 (K : Type*) [Field K] : Nonempty (AddCommGroup K) ∧ Nonempty (CommGroup Kˣ) ∧
    (∀ x : K, IsUnit x ↔ x ≠ 0) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, fun _ => isUnit_iff_ne_zero⟩
abbrev UnderlyingAbelianGroups := p017_l20

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem p017_l23 (a b : K) :
    (0 < a → 0 < b → 0 < a + b ∧ 0 < a * b) ∧
    (a = 0 ∨ 0 < a ∨ 0 < -a) ∧ ¬(0 < a ∧ 0 < -a) :=
  ⟨fun first second => ⟨add_pos first second, mul_pos first second⟩,
    by rcases lt_trichotomy a 0 with neg | zero | pos <;> simp [*, neg_pos],
    fun both => (neg_pos.mp both.2).not_ge both.1.le⟩
abbrev PositiveConeLaws := @p017_l23

theorem p017_l28 (a b : K) : a < b ↔ 0 < b + -a := by rw [← sub_eq_add_neg, sub_pos]
abbrev CompareByDifference := @p017_l28

theorem p017_l30 : IsStrictOrderedRing ℚ := inferInstance
abbrev RationalOrder := p017_l30

def p017_l32 (K : Type*) [LinearOrder K] :=
  ∀ members : Set K, members.Nonempty → BddAbove members → ∃ value, IsLUB members value
abbrev SupremumProperty := p017_l32

def p018_l02 (members : Set K) := {bound : K | ∀ x ∈ members, x < bound}
abbrev StrictUpperBounds := @p018_l02

theorem p018_l04 {members : Set K} {a b : K} (bound : a ∈ p018_l02 members) (higher : a < b) :
    b ∈ p018_l02 members := fun x member => (bound x member).trans higher
abbrev RaiseStrictBound := @p018_l04

theorem p018_l06_counterexample :
    BddAbove ({0} : Set ℝ) ∧ ¬∃ value, IsLeast (p018_l02 ({0} : Set ℝ)) value := by
  refine ⟨bddAbove_singleton, ?_⟩
  rintro ⟨value, strict, least⟩
  have positive := strict 0 (mem_singleton _)
  have smaller : value / 2 ∈ p018_l02 ({0} : Set ℝ) := by
    rintro x (rfl : x = 0)
    exact half_pos positive
  exact (half_lt_self positive).not_ge (least smaller)
abbrev StrictUpperBoundsMayLackLeast := p018_l06_counterexample

theorem p018_l06_corrected (members : Set K) :
    (p018_l02 members).Nonempty ↔ BddAbove members := by
  constructor
  · rintro ⟨bound, strict⟩
    exact ⟨bound, fun _ member => (strict _ member).le⟩
  · rintro ⟨bound, weak⟩
    exact ⟨bound + 1, fun x member => (weak member).trans_lt (lt_add_one _)⟩
abbrev StrictBoundExistence := @p018_l06_corrected

theorem p018_l08 {members : Set K} {value : K} (least : IsLUB members value) (candidate : K) :
    (candidate ∈ upperBounds members ↔ value ≤ candidate) ∧
    (value < candidate → candidate ∈ p018_l02 members) ∧
    (value ∈ p018_l02 members ↔ value ∉ members) := by
  refine ⟨(isLUB_le_iff least).symm, fun larger x member => (least.1 member).trans_lt larger,
    fun strict member => (lt_irrefl value) (strict value member), ?_⟩
  intro absent x member
  exact lt_of_le_of_ne (least.1 member) fun equal => absent (equal ▸ member)
abbrev UpperBoundsAboveSupremum := @p018_l08

theorem p018_l12 (K : Type*) [LinearOrder K] :
    SupremumProperty K ↔
    ∀ members : Set K, members.Nonempty → BddBelow members → ∃ value, IsGLB members value := by
  constructor
  · intro sup members inhabited bounded
    obtain ⟨x, member⟩ := inhabited
    obtain ⟨value, least⟩ := sup (lowerBounds members) bounded
      ⟨x, fun _ lower => lower member⟩
    exact ⟨value, isLUB_lowerBounds.mp least⟩
  · intro inf members inhabited bounded
    obtain ⟨x, member⟩ := inhabited
    obtain ⟨value, greatest⟩ := inf (upperBounds members) bounded
      ⟨x, fun _ upper => upper member⟩
    exact ⟨value, isGLB_upperBounds.mp greatest⟩
abbrev EquivalentCompletenessLaws := p018_l12

abbrev p018_l15 (members : Set K) (value : K) := IsGLB members value
abbrev Infimum := @p018_l15
end Fields

section Factorials
def factorialSum (last : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (last + 1), (k.factorial : ℚ)⁻¹

private def barrier (n : ℕ) := factorialSum n + (n.factorial : ℚ)⁻¹

private lemma sumStep (n : ℕ) :
    factorialSum (n + 1) = factorialSum n + ((n + 1).factorial : ℚ)⁻¹ :=
  Finset.sum_range_succ _ _

private lemma increasingSum : StrictMono factorialSum := by
  apply strictMono_nat_of_lt_succ
  intro n
  have positive := Nat.factorial_pos (n + 1)
  rw [sumStep]
  exact lt_add_of_pos_right _ (by positivity)

private lemma barrierDifference (n : ℕ) :
    barrier n - barrier (n + 1) = ((n : ℚ) - 1) / (n + 1).factorial := by
  unfold barrier
  rw [sumStep, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have positive := Nat.factorial_pos n
  field_simp
  ring

private lemma barrierAbove {n : ℕ} (positive : 1 ≤ n) (index : ℕ) :
    factorialSum index < barrier n := by
  have decreasing : AntitoneOn barrier (Ici 1) := by
    apply antitoneOn_nat_Ici_of_succ_le
    intro k large
    rw [← sub_nonneg, barrierDifference]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast large)) (by positivity)
  have strict (k : ℕ) : factorialSum k < barrier k := by
    have := Nat.factorial_pos k
    exact lt_add_of_pos_right _ (by positivity)
  rcases le_total index n with early | late
  · exact (increasingSum.monotone early).trans_lt (strict n)
  · exact (strict index).trans_le (decreasing positive (positive.trans late) late)

private lemma scaledSumIntegral (n : ℕ) :
    ∃ integer : ℤ, factorialSum n * n.factorial = integer := by
  induction n with
  | zero => exact ⟨1, by simp [factorialSum]⟩
  | succ n previous =>
    obtain ⟨integer, scaled⟩ := previous
    refine ⟨integer * (n + 1 : ℕ) + 1, ?_⟩
    have positive := Nat.factorial_pos (n + 1)
    rw [sumStep, add_mul, inv_mul_cancel₀ (by positivity), Nat.factorial_succ, Nat.cast_mul,
      Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, ← scaled]
    ring

theorem p018_l17 : ¬SupremumProperty ℚ ∧
    (∀ n, factorialSum n < 3) ∧ ¬∃ value : ℚ, IsLUB (range factorialSum) value := by
  have bounded (n : ℕ) : factorialSum n < 3 := by
    have bound := barrierAbove (n := 1) le_rfl n
    have initial : barrier 1 = 3 := by
      norm_num [barrier, factorialSum, Finset.sum_range_succ, Nat.factorial]
    rwa [initial] at bound
  have impossible : ¬∃ value : ℚ, IsLUB (range factorialSum) value := by
    rintro ⟨value, least⟩
    let n := value.den + 2
    have large : 1 < n := by unfold n; omega
    have positive : (0 : ℚ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have decrease : barrier (n + 1) < barrier n := by
      rw [← sub_pos, barrierDifference]
      have := Nat.factorial_pos (n + 1)
      exact div_pos (sub_pos.mpr (by exact_mod_cast large)) (by positivity)
    have below : factorialSum n < value :=
      (increasingSum (Nat.lt_succ_self n)).trans_le (least.1 (mem_range_self _))
    have above : value < barrier n := by
      refine lt_of_le_of_lt (least.2 ?_) decrease
      rintro _ ⟨k, rfl⟩
      exact (barrierAbove (by omega : 1 ≤ n + 1) k).le
    obtain ⟨integer, scaled⟩ := scaledSumIntegral n
    obtain ⟨factor, factorization⟩ := Nat.dvd_factorial value.den_pos
      (show value.den ≤ n by unfold n; omega)
    have integral : value * n.factorial = ((value.num * (factor : ℤ) : ℤ) : ℚ) := by
      have nonzero : (value.den : ℚ) ≠ 0 := by exact_mod_cast value.den_ne_zero
      rw [factorization, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← mul_assoc,
        ← (div_eq_iff nonzero).mp value.num_div_den]
    have lower := mul_lt_mul_of_pos_right below positive
    have upper := mul_lt_mul_of_pos_right above positive
    rw [scaled, integral] at lower
    rw [integral, barrier, add_mul, scaled, inv_mul_cancel₀ positive.ne'] at upper
    have first : integer < value.num * (factor : ℤ) := by exact_mod_cast lower
    have second : value.num * (factor : ℤ) < integer + 1 := by exact_mod_cast upper
    omega
  exact ⟨fun complete => impossible (complete _ (range_nonempty _)
    ⟨3, by rintro _ ⟨n, rfl⟩; exact (bounded n).le⟩), bounded, impossible⟩
abbrev RationalFactorialGap := p018_l17
end Factorials

section RealSystems
variable (K L : Type*) [Field K] [ConditionallyCompleteLinearOrder K] [IsStrictOrderedRing K]
  [Field L] [ConditionallyCompleteLinearOrder L] [IsStrictOrderedRing L]

theorem p016_l29 : Archimedean K ∧ Nonempty (K ≃+*o L) :=
  ⟨inferInstance, ⟨ConditionallyCompleteLinearOrderedField.inducedOrderRingIso K L⟩⟩
abbrev CompleteFieldIsomorphism := @p016_l29

-- Least upper bounds use `≤` because of Errata Copson-007.
theorem p018_l26 : SupremumProperty ℝ :=
  fun members inhabited bounded => ⟨sSup members, isLUB_csSup inhabited bounded⟩
abbrev RealSupremumProperty := p018_l26

theorem p018_l32 (n : ℕ) (p q : ℤ) (nonzero : q ≠ 0) :
    ((n + 1 : ℕ) : K) = 1 + (n : K) ∧ ((-p : ℤ) : K) = -(p : K) ∧
    (((p : ℚ) / q : ℚ) : K) = (p : K) * (q : K)⁻¹ ∧ (q : K) * (q : K)⁻¹ = 1 := by
  simp [add_comm, div_eq_mul_inv, mul_inv_cancel₀ (show (q : K) ≠ 0 by exact_mod_cast nonzero)]
abbrev IntegerAndFractionArithmetic := @p018_l32

variable {K}
theorem p019_l07 {a b : K} (positive : 0 < a) (target : 0 < b) :
    ∃ k : ℕ, 0 < k ∧ b < k * a := by
  obtain ⟨k, larger⟩ := exists_nat_gt (b / a)
  exact ⟨k, by exact_mod_cast (div_pos target positive).trans larger,
    (div_lt_iff₀ positive).mp larger⟩
abbrev ArchimedeanMultiple := @p019_l07

theorem p019_l19 {a b : K} (order : b < a) : ∃ q : ℚ, b < (q : K) ∧ (q : K) < a :=
  exists_rat_btwn order
abbrev RationalDensity := @p019_l19

theorem p019_l21 {a b : K} (order : b < a) :
    ∃ n : ℕ, 0 < n ∧ 1 < n * (a - b) ∧ ∃ m : ℤ,
      IsLeast {k : ℤ | (n : K) * b < k} m ∧
      b < (m : K) / n ∧ (m : K) / n < a := by
  letI := Archimedean.floorRing K
  obtain ⟨n, positive, wide⟩ := p019_l07 (sub_pos.mpr order) zero_lt_one
  have denominator : (0 : K) < n := by exact_mod_cast positive
  let m := ⌊(n : K) * b⌋ + 1
  have larger : (n : K) * b < m := by
    simpa [m] using Int.lt_floor_add_one ((n : K) * b)
  refine ⟨n, positive, wide, m, ⟨larger, ?_⟩, (lt_div_iff₀ denominator).mpr ?_,
    (div_lt_iff₀ denominator).mpr ?_⟩
  · intro k member
    exact Int.add_one_le_iff.mpr (Int.floor_lt.mpr member)
  · rwa [mul_comm]
  · unfold m
    rw [Int.cast_add, Int.cast_one]
    linarith [Int.floor_le ((n : K) * b)]
abbrev LeastNumeratorWitness := @p019_l21

theorem p019_l27 (a : K) : IsLUB ((fun q : ℚ => (q : K)) '' {q | (q : K) ≤ a}) a := by
  constructor
  · rintro _ ⟨q, member, rfl⟩
    exact member
  · intro candidate upper
    by_contra! smaller
    obtain ⟨q, larger, lower⟩ := p019_l19 smaller
    exact larger.not_ge (upper ⟨q, lower.le, rfl⟩)
abbrev SupremumOfRationalSection := @p019_l27
end RealSystems
end Copson.MetricSpaces.Chapter01
