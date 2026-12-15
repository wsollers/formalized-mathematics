import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Int.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Ring

/-! §0.1. The arithmetic assumptions as properties of ℕ, and the three induction rules. -/

namespace Bridger.RealAnalysisConstructive.Chapter00

open Set

theorem p018_l07 (m n : ℕ) : m + n = n + m ∧ m * n = n * m :=
  ⟨add_comm _ _, mul_comm _ _⟩

abbrev NaturalCommutativity := p018_l07

theorem p018_l08 (k m n : ℕ) :
    k + (m + n) = k + m + n ∧ k * (m * n) = k * m * n :=
  ⟨(add_assoc _ _ _).symm, (mul_assoc _ _ _).symm⟩

abbrev NaturalAssociativity := p018_l08

theorem p018_l09 (k m n : ℕ) : k * (m + n) = k * m + k * n := mul_add _ _ _

abbrev NaturalDistributivity := p018_l09

theorem p018_l10 (m : ℕ) : m + 0 = m := add_zero _

abbrev NaturalZero := p018_l10

theorem p018_l11 (m : ℕ) : m * 1 = m := mul_one _

abbrev NaturalOne := p018_l11

theorem p018_l13 (m n k : ℕ) (h : m + k = n + k) : m = n := Nat.add_right_cancel h

abbrev NaturalAdditionCancellation := p018_l13

theorem p018_l14 (m n k : ℕ) (h : m * k = n * k) (hk : k ≠ 0) : m = n :=
  mul_right_cancel₀ hk h

abbrev NaturalMultiplicationCancellation := p018_l14

theorem p018_l16 (m n : ℕ) : m < n ↔ ∃ k : ℕ, k ≠ 0 ∧ m + k = n := by
  constructor
  · intro h
    exact ⟨n - m, by omega, by omega⟩
  · rintro ⟨k, hk, h⟩
    omega

abbrev NaturalPositiveGap := p018_l16

theorem p018_l17 (m n : ℕ) : m ≤ n ↔ ¬ m > n := not_lt.symm

abbrev NaturalWeakOrder := p018_l17

theorem p018_l18 (m n k : ℕ) :
    (m + k < n + k ↔ m < n) ∧ (m + k ≤ n + k ↔ m ≤ n) := by omega

abbrev NaturalTranslation := p018_l18

theorem p018_l19 (m n k : ℕ) (hk : k ≠ 0) :
    (m * k < n * k ↔ m < n) ∧ (m * k ≤ n * k ↔ m ≤ n) :=
  ⟨mul_lt_mul_iff_left₀ (Nat.pos_of_ne_zero hk), mul_le_mul_iff_left₀ (Nat.pos_of_ne_zero hk)⟩

abbrev NaturalPositiveScaling := p018_l19

theorem p018_l20 (m n : ℕ) : m < n ∨ n < m ∨ m = n := by omega

abbrev NaturalTrichotomy := p018_l20

abbrev notation_0_1_1 := ℕ

abbrev WholeNumbers := notation_0_1_1

theorem p019_l05 (S : Set ℕ) (h0 : 0 ∈ S) (step : ∀ n ∈ S, n + 1 ∈ S) :
    S = univ := by
  apply eq_univ_of_forall
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => exact step n ih

abbrev MathematicalInduction := p019_l05

theorem p019_l12 (S : Set ℕ) (k : ℕ) (hk : k ∈ S) (step : ∀ n ∈ S, n + 1 ∈ S)
    (n : ℕ) (hn : k ≤ n) : n ∈ S := by
  induction n, hn using Nat.le_induction with
  | base => exact hk
  | succ n _ ih => exact step n ih

abbrev InductionVariationOne := p019_l12

theorem p019_l14 (S : Set ℕ) (h0 : 0 ∈ S)
    (step : ∀ n : ℕ, (∀ i ≤ n, i ∈ S) → n + 1 ∈ S) : S = univ := by
  have allInitial : {n : ℕ | ∀ i ≤ n, i ∈ S} = univ := by
    apply p019_l05
    · intro i hi
      exact (Nat.eq_zero_of_le_zero hi).symm ▸ h0
    · intro n hn i hi
      rcases Nat.eq_or_lt_of_le hi with h | h
      · subst i
        exact step n hn
      · exact hn i (Nat.le_of_lt_succ h)
  apply eq_univ_of_forall
  intro i
  have h : i ∈ {n : ℕ | ∀ j ≤ n, j ∈ S} := by rw [allInitial]; exact mem_univ _
  exact h i le_rfl

abbrev InductionVariationTwo := p019_l14

theorem p019_l10 :
    let basic := ∀ S : Set ℕ, 0 ∈ S → (∀ n ∈ S, n + 1 ∈ S) → S = univ
    let shifted := ∀ (S : Set ℕ) (k : ℕ), k ∈ S → (∀ n ∈ S, n + 1 ∈ S) →
      ∀ n ≥ k, n ∈ S
    let strong := ∀ S : Set ℕ, 0 ∈ S → (∀ n : ℕ, (∀ i ≤ n, i ∈ S) → n + 1 ∈ S) →
      S = univ
    (basic ↔ shifted) ∧ (basic ↔ strong) := by
  refine ⟨⟨fun _ => p019_l12, ?_⟩, ⟨fun _ => p019_l14, ?_⟩⟩
  · intro shift S h0 step
    exact eq_univ_of_forall fun n => shift S 0 h0 step n (Nat.zero_le _)
  · intro strong S h0 step
    exact strong S h0 fun n h => step n (h n le_rfl)

abbrev EquivalentInductionRules := p019_l10

theorem p019_l16 (fallen : ℕ → ℕ → Prop) (k : ℕ) (hit : fallen k 0)
    (nextFall : ∀ i t, fallen i t → fallen (i + 1) (t + 1)) (n : ℕ) (hn : k ≤ n) :
    fallen n (n - k) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using hit
  | succ n h ih =>
    rw [show n + 1 - k = n - k + 1 by omega]
    exact nextFall _ _ ih

abbrev DominoFallTime := p019_l16

theorem example_0_1_2 (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  refine p019_l12 {k | ∑ i ∈ Finset.range k, (2 * i + 1) = k ^ 2} 1
    (by simp) ?_ n hn
  intro k ih
  change ∑ i ∈ Finset.range k, (2 * i + 1) = k ^ 2 at ih
  change ∑ i ∈ Finset.range (k + 1), (2 * i + 1) = (k + 1) ^ 2
  rw [Finset.sum_range_succ, ih]
  ring

abbrev FirstOddNumbers := example_0_1_2

theorem p020_l13 (z : ℤ) : ∃ n : ℕ, z = n ∨ z = -(n : ℤ) := by
  refine ⟨z.natAbs, ?_⟩
  cases z with
  | ofNat n => exact Or.inl rfl
  | negSucc n => exact Or.inr rfl

abbrev IntegerSigns := p020_l13

abbrev notation_0_1_3 := ℤ

abbrev Integers := notation_0_1_3

end Bridger.RealAnalysisConstructive.Chapter00
