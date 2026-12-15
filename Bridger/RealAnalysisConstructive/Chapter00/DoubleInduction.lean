import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Init
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-! Exercises 10 and 11. Shift a window of factors or a window of indices. -/

namespace Bridger.RealAnalysisConstructive.Chapter00

def consecutive (k : ℤ) (n : ℕ) : ℤ := ∏ i ∈ Finset.range n, (k + i)

private theorem removeFirst (k : ℤ) (n : ℕ) :
    consecutive k (n + 1) = consecutive (k + 1) n * k := by
  unfold consecutive
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_zero, add_zero, Nat.cast_succ]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  ring

theorem exercise_0_2_10_step (k : ℤ) (n : ℕ) :
    consecutive (k + 1) (n + 1) - consecutive k (n + 1) =
    ((n : ℤ) + 1) * consecutive (k + 1) n := by
  have last : consecutive (k + 1) (n + 1) =
      consecutive (k + 1) n * (k + 1 + n) :=
    Finset.prod_range_succ (fun i : ℕ => k + 1 + i) n
  rw [last, removeFirst k n]
  ring

abbrev ConsecutiveProductDifference := exercise_0_2_10_step

theorem exercise_0_2_10 (n : ℕ) (k : ℤ) : (Nat.factorial n : ℤ) ∣ consecutive k n := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    have differenceDvd (z : ℤ) : (Nat.factorial (n + 1) : ℤ) ∣
        consecutive (z + 1) (n + 1) - consecutive z (n + 1) := by
      obtain ⟨q, hq⟩ := ih (z + 1)
      rw [exercise_0_2_10_step, hq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      exact ⟨q, (mul_assoc _ _ _).symm⟩
    induction k using Int.induction_on with
    | zero => rw [removeFirst, mul_zero]; exact dvd_zero _
    | succ i hi =>
      have h := dvd_add (differenceDvd i) hi
      simpa only [sub_add_cancel] using h
    | pred i hi =>
      have h := dvd_sub hi (differenceDvd (-(i : ℤ) - 1))
      simpa only [sub_add_cancel, sub_sub_cancel] using h

abbrev FactorialDividesConsecutiveProduct := exercise_0_2_10

def ConstantBlock {α : Type} (x : ℕ → α) (a b : ℕ) : Prop :=
  ∀ i j : ℕ, a ≤ i → i ≤ b → a ≤ j → j ≤ b → x i = x j

theorem exercise_0_2_11_base (α : Type) (x : ℕ → α) (a : ℕ) : ConstantBlock x a a := by
  intro i j hi hi' hj hj'
  exact congrArg x (by omega)

abbrev SingletonBlock := exercise_0_2_11_base

theorem exercise_0_2_11_figure (n : ℕ) :
    Finset.Icc 1 n ∩ Finset.Icc 2 (n + 1) = Finset.Icc 2 n ∧
    (Finset.Icc 2 n).card = n - 1 ∧ ((Finset.Icc 2 n).Nonempty ↔ 2 ≤ n) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    simp only [Finset.mem_inter, Finset.mem_Icc]
    omega
  · rw [Nat.card_Icc]
    omega
  · exact Finset.nonempty_Icc

abbrev OverlappingInductionWindows := exercise_0_2_11_figure

theorem exercise_0_2_11_step (α : Type) (x : ℕ → α) (n : ℕ) (hn : 2 ≤ n)
    (first : ConstantBlock x 1 n) (last : ConstantBlock x 2 (n + 1)) :
    ConstantBlock x 1 (n + 1) := by
  have middle (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n + 1) : x i = x 2 := by
    by_cases h : i ≤ n
    · exact first i 2 hi h (by decide) hn
    · exact last i 2 (by omega) hi' le_rfl (by omega)
  intro i j hi hi' hj hj'
  exact (middle i hi hi').trans (middle j hj hj').symm

abbrev EqualityThroughOverlap := exercise_0_2_11_step

theorem exercise_0_2_11 :
    ∃ x : ℕ → ℕ, ConstantBlock x 1 1 ∧ ConstantBlock x 2 2 ∧
      ¬ (Finset.Icc 2 1 : Finset ℕ).Nonempty ∧ ¬ ConstantBlock x 1 2 := by
  refine ⟨id, exercise_0_2_11_base _ _ _, exercise_0_2_11_base _ _ _,
    fun h => (by decide : ¬ 2 ≤ (1 : ℕ)) ((exercise_0_2_11_figure 1).2.2.mp h), ?_⟩
  intro h
  exact (by decide : (1 : ℕ) ≠ 2) (h 1 2 le_rfl (by decide) (by decide) le_rfl)

abbrev InductionBreaksAtTwo := exercise_0_2_11

end Bridger.RealAnalysisConstructive.Chapter00
