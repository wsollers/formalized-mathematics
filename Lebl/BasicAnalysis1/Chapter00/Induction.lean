import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Find
import Mathlib.Order.Bounds.Defs

/-! §0.3.2. We keep the lower bound explicit so that predecessor steps
and the change to a zero base have their usual arithmetic meanings. -/

namespace Lebl.BasicAnalysis1.Chapter00

theorem p012_l28 (S : Set ℕ) (m : ℕ) :
    IsLeast S m ↔ m ∈ S ∧ ∀ n ∈ S, m ≤ n :=
  ⟨fun h => ⟨h.1, fun _ hn => h.2 hn⟩, fun h => ⟨h.1, fun _ hn => h.2 _ hn⟩⟩

abbrev LeastElementCriterion := p012_l28

def PositiveWellOrdering : Prop :=
  ∀ S : Set ℕ, (∀ n ∈ S, 1 ≤ n) → S.Nonempty → ∃ m, IsLeast S m

theorem p012_l32 : PositiveWellOrdering := by
  classical
  intro S _ h
  have hex : ∃ n, n ∈ S := h
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hn => Nat.find_min' hex hn⟩

abbrev PositiveNaturalsWellOrdered := p012_l32

def OrdinaryInduction : Prop :=
  ∀ P : ℕ → Prop, P 1 → (∀ n, 1 ≤ n → P n → P (n + 1)) → ∀ n, 1 ≤ n → P n

def StrongInduction : Prop :=
  ∀ P : ℕ → Prop, P 1 →
    (∀ n, 1 ≤ n → (∀ k, 1 ≤ k → k ≤ n → P k) → P (n + 1)) → ∀ n, 1 ≤ n → P n

theorem p012_l53 (n : ℕ) (hn : 1 < n) : 1 ≤ n - 1 ∧ n - 1 + 1 = n := by omega

abbrev PositivePredecessor := p012_l53

private theorem ordinaryOfLeast (wo : PositiveWellOrdering) : OrdinaryInduction := by
  intro P base step n hn
  by_contra bad
  let S := {k : ℕ | 1 ≤ k ∧ ¬P k}
  obtain ⟨m, hm, least⟩ := wo S (fun _ hk => hk.1) ⟨n, hn, bad⟩
  have h₁ : 1 ≤ m := hm.1
  have hne : m ≠ 1 := fun h => hm.2 (h.symm ▸ base)
  obtain ⟨hpos, hsucc⟩ := p012_l53 m (by omega)
  have prev : P (m - 1) := by
    by_contra h
    have : m ≤ m - 1 := least (show m - 1 ∈ S from ⟨hpos, h⟩)
    omega
  exact hm.2 (hsucc ▸ step (m - 1) hpos prev)

theorem theorem_0_3_6 : OrdinaryInduction := ordinaryOfLeast p012_l32

abbrev InductionFromOne := theorem_0_3_6

theorem p012_l49 (start : ℕ) (P : ℕ → Prop) (base : P start)
    (step : ∀ n, start ≤ n → P n → P (n + 1)) (n : ℕ) (hn : start ≤ n) : P n := by
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ k hk ih => exact step k hk ih

abbrev InductionFromAnyBase := p012_l49

theorem p013_l05 (n : ℕ) : n.factorial = ∏ k ∈ Finset.range n, (k + 1) :=
  Nat.factorial_eq_prod_range_add_one n

abbrev FactorialProduct := p013_l05

theorem example_0_3_7 : ∀ n : ℕ, 1 ≤ n → 2 ^ (n - 1) ≤ n.factorial := by
  refine theorem_0_3_6 (fun n => 2 ^ (n - 1) ≤ n.factorial) (by decide) ?_
  intro n hn ih
  rw [Nat.factorial_succ, show n + 1 - 1 = n - 1 + 1 by omega, pow_succ']
  exact Nat.mul_le_mul (by omega) ih

abbrev FactorialDominatesDoubling := example_0_3_7

theorem example_0_3_8 {K : Type*} [Field K] (c : K) (hc : c ≠ 1) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), c ^ i = (1 - c ^ (n + 1)) / (1 - c) := by
  rw [geom_sum_eq hc, ← neg_div_neg_eq (c ^ (n + 1) - 1) (c - 1), neg_sub, neg_sub]

abbrev GeometricSumFromZero := @example_0_3_8

theorem exercise_0_3_2 : StrongInduction ↔ OrdinaryInduction := by
  constructor
  · intro strong P base step
    exact strong P base (fun n hn all => step n hn (all n hn le_rfl))
  · intro ordinary P base step n hn
    have block : ∀ m : ℕ, 1 ≤ m → ∀ k, 1 ≤ k → k ≤ m → P k := by
      refine ordinary (fun m => ∀ k, 1 ≤ k → k ≤ m → P k) ?_ ?_
      · intro k hk h
        exact (le_antisymm hk h) ▸ base
      · intro m hm ih k hk h
        by_cases hkm : k ≤ m
        · exact ih k hk hkm
        · rw [show k = m + 1 by omega]
          exact step m hm ih
    exact block n hn n hn le_rfl

abbrev StrongAndOrdinaryAreEquivalent := exercise_0_3_2

theorem theorem_0_3_9 : StrongInduction := exercise_0_3_2.mpr theorem_0_3_6

abbrev StrongInductionFromOne := theorem_0_3_9

theorem exercise_0_3_18 : OrdinaryInduction → PositiveWellOrdering := by
  intro ordinary S hpos hS
  obtain ⟨n, hn⟩ := hS
  by_contra noLeast
  have missing : ∀ k, 1 ≤ k → k ∉ S := by
    refine (exercise_0_3_2.mpr ordinary) (fun k => k ∉ S) ?_ ?_
    · exact fun h => noLeast ⟨1, h, fun m hm => hpos m hm⟩
    · intro k _ ih hk
      apply noLeast
      refine ⟨k + 1, hk, ?_⟩
      intro m hm
      by_contra h
      exact ih m (hpos m hm) (by omega) hm
  exact missing n (hpos n hn) hn

abbrev WellOrderingByInduction := exercise_0_3_18

theorem p012_l33 : PositiveWellOrdering ↔ OrdinaryInduction :=
  ⟨ordinaryOfLeast, exercise_0_3_18⟩

abbrev WellOrderingAndInduction := p012_l33

end Lebl.BasicAnalysis1.Chapter00
