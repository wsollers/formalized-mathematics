import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! Exercise 4.2.5 (PDF 85). Translate the center by the binomial
formula alone, before invoking any results on analyticity. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

def translated (a b : ℝ) (n m : ℕ) :=
  (n.factorial:ℝ) / ((m.factorial:ℝ) * ((n-m).factorial:ℝ)) * (b-a)^(n-m)

theorem exercise_4_2_5 (a b x : ℝ) (n : ℕ) :
    (x-a)^n = ∑ m ∈ Finset.range (n+1), translated a b n m * (x-b)^m := by
  rw [show x-a = x-b+(b-a) by ring, add_pow]
  refine Finset.sum_congr rfl fun m member => ?_
  have degree : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp member)
  have nonzero (k : ℕ) : (k.factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero k
  have coefficient : (n.choose m : ℝ) =
      (n.factorial : ℝ) / ((m.factorial : ℝ) * ((n-m).factorial : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero (nonzero m) (nonzero (n-m))), ← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial degree
  rw [coefficient, translated]
  ring

abbrev TranslatePowerAtNewCenter := exercise_4_2_5

end

end Tao.Analysis2.Chapter04
