import Bartle.RealAnalysis.Chapter01.Induction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-! §1.2. Sharp starting indices, reciprocal square roots and recurrence bounds. -/

namespace Bartle.RealAnalysis.Chapter01

open Set

theorem example_1_2_4_d :
    (∀ k : ℕ, 1 ≤ k → 2*k+1 < 2^k → 2*(k+1)+1 < 2^(k+1)) ∧
    ∀ n : ℕ, 1 ≤ n → (2*n+1 < 2^n ↔ 3 ≤ n) := by
  have step (k : ℕ) (hk : 1 ≤ k) (h : 2*k+1 < 2^k) : 2*(k+1)+1 < 2^(k+1) := by
    rw [pow_succ]
    omega
  refine ⟨step,fun n hn => ⟨?_,?_⟩⟩
  · intro h
    by_contra! hl
    interval_cases n <;> norm_num at h
  · exact principle_1_2_3 3 (by decide) (fun k => 2*k+1 < 2^k) (by decide)
      (fun k hk => step k (by omega)) n

theorem example_1_2_4_e : ∀ n : ℕ, 1 ≤ n → 2^n ≤ (n+1).factorial := by
  apply p025_l10
  · decide
  · intro k hk ih
    rw [pow_succ',Nat.factorial_succ (k+1)]
    exact Nat.mul_le_mul (by omega) ih

theorem hint_1_2_13 (k : ℕ) (hk : 1 ≤ k) (h : k < 2^k) :
    k+1 < 2^k+1 ∧ 2^k+1 < 2^k+2^k ∧ 2^k+2^k = 2^(k+1) := by
  rw [pow_succ]
  omega

theorem exercise_1_2_13 : ∀ n : ℕ, 1 ≤ n → n < 2^n := by
  apply p025_l10
  · decide
  · intro k hk ih
    obtain ⟨a,b,c⟩ := hint_1_2_13 k hk ih
    exact (a.trans b).trans_eq c

theorem exercise_1_2_14 : ∀ n : ℕ, 4 ≤ n → 2^n < n.factorial := by
  apply principle_1_2_3 4 (by decide)
  · decide
  · intro k hk ih
    rw [pow_succ',Nat.factorial_succ]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 2))
      (Nat.mul_le_mul_right _ (by omega))

theorem exercise_1_2_15 : ∀ n : ℕ, 5 ≤ n → 2*n-3 ≤ 2^(n-2) := by
  apply principle_1_2_3 5 (by decide)
  · decide
  · intro k hk ih
    rw [show k+1-2 = k-2+1 by omega, pow_succ]
    omega

theorem exercise_1_2_16 (n : ℕ) (hn : 1 ≤ n) : n^2 < 2^n ↔ n = 1 ∨ 5 ≤ n := by
  by_cases h : 5 ≤ n
  · refine iff_of_true ?_ (Or.inr h)
    refine principle_1_2_3 5 (by decide) (fun k => k^2 < 2^k) (by decide) ?_ n h
    intro k hk ih
    rw [pow_succ 2 k]
    nlinarith [Nat.mul_le_mul_right k hk]
  · have h4 : n ≤ 4 := by omega
    interval_cases n <;> decide

noncomputable def rootSum (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, 1/√((i : ℝ)+1)

theorem exercise_1_2_18_counterexample :
    rootSum 1 = √(1 : ℝ) ∧ ¬ (∀ n : ℕ, 1 ≤ n → √(n : ℝ) < rootSum n) := by
  have h : rootSum 1 = √(1 : ℝ) := by simp [rootSum]
  exact ⟨h,fun he => (he 1 le_rfl).ne (by simpa using h.symm)⟩

theorem hint_1_2_18 (k : ℕ) (hk : 1 ≤ k) :
    √((k : ℝ)+1) < √(k : ℝ) + 1/√((k : ℝ)+1) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  have he := Real.sqrt_lt_sqrt hk'.le (show (k : ℝ) < k+1 by linarith)
  have ht := mul_lt_mul_of_pos_left he (Real.sqrt_pos.mpr hk')
  rw [Real.mul_self_sqrt hk'.le] at ht
  have hp : 0 < √((k : ℝ)+1) := by positivity
  have bound : √((k : ℝ)+1) - √(k : ℝ) < 1/√((k : ℝ)+1) := by
    rw [lt_div_iff₀ hp, sub_mul, Real.mul_self_sqrt (by positivity)]
    linarith
  linarith

theorem exercise_1_2_18_corrected : ∀ n : ℕ, 1 ≤ n →
    √(n : ℝ) ≤ rootSum n ∧ (√(n : ℝ) < rootSum n ↔ 2 ≤ n) := by
  apply p025_l10
  · simp [rootSum]
  · intro k hk ih
    have h := (hint_1_2_18 k hk).trans_le (add_le_add ih.1 le_rfl)
    have e : √((k+1 : ℕ) : ℝ) < rootSum (k+1) := by
      simpa only [rootSum, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one] using h
    exact ⟨e.le,iff_of_true e (by omega)⟩

theorem exercise_1_2_19 (S : Set ℕ) (hs : S ⊆ Ici 1) (hp : ∀ k : ℕ, 1 ≤ k → 2^k ∈ S)
    (hd : ∀ k : ℕ, k ∈ S → 2 ≤ k → k-1 ∈ S) : S = Ici 1 := by
  refine Subset.antisymm hs fun n hn => ?_
  have descend : ∀ d : ℕ, n+d ∈ S → n ∈ S := by
    intro d
    induction d with
    | zero => exact id
    | succ d ih =>
      intro h
      apply ih
      change 1 ≤ n at hn
      simpa [Nat.add_assoc] using hd (n+(d+1)) h (by omega)
  exact descend (2^n-n) (by rw [Nat.add_sub_of_le (exercise_1_2_13 n hn).le]; exact hp n hn)

noncomputable def exercise_1_2_20_sequence : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n+3 => (exercise_1_2_20_sequence (n+2) + exercise_1_2_20_sequence (n+1))/2

theorem exercise_1_2_20 (x : ℕ → ℝ) (h1 : x 1 = 1) (h2 : x 2 = 2)
    (hrec : ∀ n : ℕ, 1 ≤ n → x (n+2) = (x (n+1)+x n)/2) :
    ∀ n, 1 ≤ n → x n ∈ Icc (1 : ℝ) 2 := by
  let S := {n : ℕ | 1 ≤ n ∧ x n ∈ Icc (1 : ℝ) 2}
  have he : S = Ici 1 := by
    apply principle_1_2_5 S (fun _ h => h.1) ⟨le_rfl,by norm_num [h1]⟩
    intro k hk hall
    refine ⟨by omega,?_⟩
    by_cases e : k = 1
    · subst k; norm_num [h2]
    obtain ⟨_,hlo,hhi⟩ := hall (show k ∈ Icc 1 k from ⟨hk,le_rfl⟩)
    obtain ⟨_,hlo',hhi'⟩ := hall (show k-1 ∈ Icc 1 k from ⟨by omega,by omega⟩)
    have h := hrec (k-1) (by omega)
    rw [show k-1+2 = k+1 by omega, Nat.sub_add_cancel hk] at h
    exact ⟨by linarith,by linarith⟩
  exact fun n hn => (show n ∈ S by rw [he]; exact hn).2

theorem p028_l37 : ∀ n, 1 ≤ n → exercise_1_2_20_sequence n ∈ Icc (1 : ℝ) 2 := by
  apply exercise_1_2_20 exercise_1_2_20_sequence rfl rfl
  intro n hn
  cases n with
  | zero => omega
  | succ n => rfl

noncomputable section

abbrev ExponentialThreshold := @example_1_2_4_d
abbrev ShiftedFactorial := @example_1_2_4_e
abbrev ExponentialStep := @hint_1_2_13
abbrev ExponentialDominates := @exercise_1_2_13
abbrev FactorialDominates := @exercise_1_2_14
abbrev ShiftedExponential := @exercise_1_2_15
abbrev SquareThreshold := @exercise_1_2_16
abbrev RootSumEndpoint := @exercise_1_2_18_counterexample
abbrev RootSumBridge := @hint_1_2_18
abbrev RootSumSharpBound := @exercise_1_2_18_corrected
abbrev PowersAndPredecessors := @exercise_1_2_19
abbrev AverageSequence := @exercise_1_2_20_sequence
abbrev AverageBounds := @exercise_1_2_20
abbrev ConcreteAverageBounds := @p028_l37

end

end Bartle.RealAnalysis.Chapter01
