import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix A.8. Index `i` in `range n` represents term `i + 1`, except for the
geometric progression, which starts with exponent zero. -/

namespace Bruckner.ElementaryRealAnalysis.AppendixA

open Finset

theorem p984_l4 (n : ℕ) :
    (∑ i ∈ range n, ((i : ℝ) + 1)) = ∑ i ∈ range n, ((n : ℝ) - i) := by
  rw [← sum_range_reflect (fun i : ℕ => (i : ℝ) + 1) n]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have h : n - 1 - i + 1 + i = n := by omega
  apply (eq_sub_iff_add_eq).mpr
  simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun k : ℕ => (k : ℝ)) h

abbrev ReverseInitialSum := p984_l4

theorem p984_l6 (n : ℕ) :
    2 * (∑ i ∈ range n, ((i : ℝ) + 1)) = (n : ℝ) * ((n : ℝ) + 1) := by
  calc
    _ = (∑ i ∈ range n, ((i : ℝ) + 1)) + ∑ i ∈ range n, ((n : ℝ) - i) := by
      rw [← p984_l4 n, two_mul]
    _ = ∑ _ ∈ range n, ((n : ℝ) + 1) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

abbrev PairOppositeSummands := p984_l6

theorem p983_l24 (n : ℕ) :
    (∑ i ∈ range n, ((i : ℝ) + 1)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  rw [mul_comm, p984_l6]

abbrev InitialSumByPairing := p983_l24

theorem p984_l18 :
    (1 : ℝ) = 1 * (1 + 1) / 2 ∧
    (1 : ℝ) + 2 = 2 * (2 + 1) / 2 ∧
    (1 : ℝ) + 2 + 3 = 3 * (3 + 1) / 2 := by
  norm_num

abbrev FirstThreeTriangularIdentities := p984_l18

theorem p984_l26 (N : ℕ) :
    ∃ P : ℕ → Prop, (∀ n, 1 ≤ n → n ≤ N → P n) ∧ ¬ (∀ n, 1 ≤ n → P n) := by
  exact ⟨fun n => n ≤ N, fun _ _ h => h, fun h => Nat.not_succ_le_self N
    (h (N + 1) (Nat.succ_pos N))⟩

abbrev FiniteChecksDoNotEstablishUniversality := p984_l26

theorem p984_l29 (P : ℕ → Prop) (h₁ : P 1) (hbad : ∃ n, 1 ≤ n ∧ ¬ P n) :
    ∃ n, 1 < n ∧ ¬ P n ∧ (∀ k, 1 ≤ k → k < n → P k) ∧ P (n - 1) := by
  classical
  obtain ⟨hpos, hfail⟩ := Nat.find_spec hbad
  have hne : Nat.find hbad ≠ 1 := fun he => hfail (he.symm ▸ h₁)
  have hprev (k : ℕ) (hk : 1 ≤ k) (hlt : k < Nat.find hbad) : P k := by
    by_contra h
    exact Nat.find_min hbad hlt ⟨hk, h⟩
  exact ⟨Nat.find hbad, by omega, hfail, hprev, hprev _ (by omega) (by omega)⟩

abbrev LeastFailureHasSuccessfulPredecessor := p984_l29

theorem p985_l19 (P : ℕ → Prop) (h₁ : P 1)
    (step : ∀ m, 1 ≤ m → P m → P (m + 1)) (n : ℕ) (hn : 1 ≤ n) : P n := by
  by_contra h
  obtain ⟨k, hk, hbad, _, hprev⟩ := p984_l29 P h₁ ⟨n, hn, h⟩
  have hnext := step (k - 1) (by omega) hprev
  rw [Nat.sub_add_cancel hk.le] at hnext
  exact hbad hnext

abbrev InductionFromOne := p985_l19

theorem p985_l4 (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ range n, ((i : ℝ) + 1)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  refine p985_l19 (fun m => (∑ i ∈ range m, ((i : ℝ) + 1)) =
    (m : ℝ) * ((m : ℝ) + 1) / 2) ?_ ?_ n hn
  · norm_num [sum_range_one]
  · intro m _ ih
    rw [sum_range_succ, ih, Nat.cast_add_one]
    ring

abbrev InitialSumByInduction := p985_l4

theorem note_392 (n : ℕ)
    (ih : (∑ i ∈ range n, ((i : ℝ) + 1) ^ 2) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6) :
    (∑ i ∈ range (n + 1), ((i : ℝ) + 1) ^ 2) =
      ((n : ℝ) + 1) * ((n : ℝ) + 2) * (2 * ((n : ℝ) + 1) + 1) / 6 := by
  rw [sum_range_succ, ih]
  ring

abbrev SquareSumSuccessorStep := note_392

theorem exercise_A_8_1 (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ range n, ((i : ℝ) + 1) ^ 2) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [sum_range_one]
  | succ n _ ih =>
    rw [note_392 n ih, Nat.cast_add_one]
    ring

abbrev SumOfInitialSquares := exercise_A_8_1

theorem exercise_A_8_2_values :
    (1 : ℕ) = 1 ∧ 1 + 3 = 4 ∧ 1 + 3 + 5 = 9 ∧
    1 + 3 + 5 + 7 = 16 ∧ 1 + 3 + 5 + 7 + 9 = 25 := by
  decide

abbrev FirstFiveOddSums := exercise_A_8_2_values

theorem exercise_A_8_2 (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ range n, (2 * i + 1)) = n ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp [sum_range_one]
  | succ n _ ih =>
    rw [sum_range_succ, ih]
    ring

abbrev OddSumIsSquare := exercise_A_8_2

theorem exercise_A_8_3 (n : ℕ) (hn : 1 ≤ n) : 3 ∣ (7 : ℤ) ^ n - 4 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, by norm_num⟩
  | succ n _ ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨7 * k + 4 ^ n, ?_⟩
    calc
      _ = 7 * ((7 : ℤ) ^ n - 4 ^ n) + 3 * 4 ^ n := by
        rw [pow_succ, pow_succ]
        ring
      _ = _ := by rw [hk]; ring

abbrev ThreeDividesPowerDifference := exercise_A_8_3

theorem exercise_A_8_4 (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 1 ≤ n) :
    1 + n * x ≤ (1 + x) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [Nat.cast_add_one, pow_succ]
    calc
      _ ≤ 1 + ((n : ℝ) + 1) * x + n * x ^ 2 :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x))
      _ = (1 + n * x) * (1 + x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (add_nonneg zero_le_one hx.le)

abbrev BernoulliInequalityByInduction := exercise_A_8_4

theorem exercise_A_8_5 (r : ℝ) (hr : r ≠ 1) (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ range (n + 1), r ^ i) = (1 - r ^ (n + 1)) / (1 - r) := by
  apply (eq_div_iff (sub_ne_zero.mpr hr.symm)).mpr
  induction n, hn using Nat.le_induction with
  | base =>
    rw [sum_range_succ, sum_range_one, pow_zero]
    ring
  | succ n _ ih =>
    rw [sum_range_succ, add_mul, ih, pow_succ r (n + 1)]
    ring

abbrev GeometricSumThroughExponentN := exercise_A_8_5

theorem exercise_A_8_6 (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ range n, ((i : ℝ) + 1) ^ 3) = (∑ i ∈ range n, ((i : ℝ) + 1)) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp [sum_range_one]
  | succ n _ ih =>
    rw [sum_range_succ, sum_range_succ, ih, p983_l24 n]
    ring

abbrev CubeSumIsSquareOfSum := exercise_A_8_6

theorem exercise_A_8_7 (n : ℕ) (hn : 1 ≤ n) :
    iteratedDeriv n (fun x : ℝ => Real.exp (2 * x)) =
      fun x => Real.exp (2 * x + n * Real.log 2) := by
  have step (a x : ℝ) :
      deriv (fun t : ℝ => Real.exp (2 * t + a)) x = Real.exp (2 * x + a + Real.log 2) := by
    have hd : HasDerivAt (fun t : ℝ => 2 * t + a) 2 x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (2 : ℝ)).add_const a
    rw [hd.exp.deriv, Real.exp_add (2 * x + a) (Real.log 2),
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  induction n, hn using Nat.le_induction with
  | base =>
    rw [iteratedDeriv_one]
    funext x
    simpa using step 0 x
  | succ n _ ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [step, Nat.cast_add_one, add_mul, one_mul, add_assoc]

abbrev IteratedDerivativeOfExponentialDouble := exercise_A_8_7

theorem exercise_A_8_8 :
    (∀ S : Set ℕ, S ⊆ Set.Ici 1 → 1 ∈ S → (∀ n ∈ S, n + 1 ∈ S) → S = Set.Ici 1) ↔
    (∀ S : Set ℕ, S ⊆ Set.Ici 1 → S.Nonempty → ∃ m, IsLeast S m) := by
  constructor
  · intro hind S hS hne
    by_contra h
    have strictBound (n : ℕ) (hb : ∀ k ∈ S, n ≤ k) : ∀ k ∈ S, n < k := by
      intro k hk
      refine lt_of_le_of_ne (hb k hk) ?_
      intro he
      exact h ⟨n, he.symm ▸ hk, fun {j} hj => hb j hj⟩
    let T := {n : ℕ | 1 ≤ n ∧ ∀ k ∈ S, n < k}
    have hT : T = Set.Ici 1 := by
      apply hind T (fun _ hn => hn.1)
      · exact ⟨le_rfl, strictBound 1 (fun _ hk => hS hk)⟩
      · intro n hn
        exact ⟨Nat.le_succ_of_le hn.1, strictBound (n + 1) (fun k hk => hn.2 k hk)⟩
    obtain ⟨k, hk⟩ := hne
    have hkt : k ∈ T := by rw [hT]; exact hS hk
    exact lt_irrefl k (hkt.2 k hk)
  · intro hleast S hS h₁ hstep
    apply Set.Subset.antisymm hS
    intro n hn
    by_contra h
    let T := Set.Ici 1 \ S
    obtain ⟨m, hm, hmin⟩ := hleast T (fun _ hk => hk.1) ⟨n, hn, h⟩
    have hm₁ : 1 ≤ m := hm.1
    have hmne : m ≠ 1 := fun he => hm.2 (he.symm ▸ h₁)
    have hprev : m - 1 ∈ S := by
      by_contra hp
      have hle : m ≤ m - 1 := hmin (show m - 1 ∈ T from ⟨show 1 ≤ m - 1 by omega, hp⟩)
      omega
    apply hm.2
    simpa only [Nat.sub_add_cancel hm₁] using hstep (m - 1) hprev

abbrev PositiveInductionIffWellOrdering := exercise_A_8_8

-- The two groups of n positions share position 1 exactly when n exceeds one.
theorem note_393 {α : Type*} (n : ℕ) (hn : 1 < n) (species : ℕ → α)
    (hleft : ∀ i < n, ∀ j < n, species i = species j)
    (hright : ∀ i ∈ Set.Icc 1 n, ∀ j ∈ Set.Icc 1 n, species i = species j) :
    ∀ i ≤ n, ∀ j ≤ n, species i = species j := by
  have same (i : ℕ) (hi : i ≤ n) : species i = species 1 := by
    rcases lt_or_eq_of_le hi with h | h
    · exact hleft i h 1 hn
    · exact hright i ⟨by omega, hi⟩ 1 ⟨le_rfl, hn.le⟩
  exact fun i hi j hj => (same i hi).trans (same j hj).symm

abbrev OverlappingGroupsAgree := @note_393

theorem exercise_A_8_9 :
    (∀ (α : Type) (species : ℕ → α), ∀ i < 1, ∀ j < 1, species i = species j) ∧
    Disjoint (Set.Iio (1 : ℕ)) (Set.Icc 1 1) ∧
    (∃ species : ℕ → Bool,
      (∀ i < 1, ∀ j < 1, species i = species j) ∧
      (∀ i ∈ Set.Icc 1 1, ∀ j ∈ Set.Icc 1 1, species i = species j) ∧
      species 0 ≠ species 1) := by
  have singleton (α : Type) (f : ℕ → α) : ∀ i < 1, ∀ j < 1, f i = f j := by
    intro i hi j hj
    exact congrArg f (by omega)
  refine ⟨singleton, Set.disjoint_left.mpr (fun _ hi hj => not_le_of_gt hi hj.1), ?_⟩
  let f : ℕ → Bool := fun i => decide (i = 0)
  refine ⟨f, singleton Bool f, ?_, by simp [f]⟩
  intro i hi j hj
  exact congrArg f ((le_antisymm hi.2 hi.1).trans (le_antisymm hj.2 hj.1).symm)

abbrev TwoBirdsBreakInduction := exercise_A_8_9

end Bruckner.ElementaryRealAnalysis.AppendixA
