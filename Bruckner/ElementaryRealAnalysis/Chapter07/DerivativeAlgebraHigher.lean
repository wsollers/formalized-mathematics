import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! §7.3.1, Exercises 6–10. The first two formulas start at index 1.
The higher derivatives are taken on a domain of unique differentiation;
local Cⁿ regularity suffices, including at endpoints. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set

variable {I : Set ℝ} {x : ℝ}

theorem exercise_7_3_6 (n : ℕ) (f : ℕ → ℝ → ℝ) (d : ℕ → ℝ)
    (hf : ∀ i ∈ Finset.Icc 1 n, HasDerivWithinAt (f i) (d i) I x) :
    HasDerivWithinAt (fun y => ∑ i ∈ Finset.Icc 1 n, f i y)
      (∑ i ∈ Finset.Icc 1 n, d i) I x :=
  HasDerivWithinAt.fun_sum hf

abbrev DerivativeOfOneBasedFiniteSum := @exercise_7_3_6

theorem exercise_7_3_7 (n : ℕ) (f : ℕ → ℝ → ℝ) (d : ℕ → ℝ)
    (hf : ∀ i ∈ Finset.Icc 1 n, HasDerivWithinAt (f i) (d i) I x) :
    HasDerivWithinAt (fun y => ∏ i ∈ Finset.Icc 1 n, f i y)
      (∑ i ∈ Finset.Icc 1 n, (∏ j ∈ (Finset.Icc 1 n).erase i, f j x) * d i) I x := by
  simpa only [smul_eq_mul] using HasDerivWithinAt.fun_finsetProd hf

abbrev DerivativeOfOneBasedFiniteProduct := @exercise_7_3_7

variable {f g : ℝ → ℝ}

theorem exercise_7_3_10 (n : ℕ) (hx : x ∈ I) (hI : UniqueDiffOn ℝ I)
    (hf : ContDiffWithinAt ℝ n f I x) (hg : ContDiffWithinAt ℝ n g I x) :
    iteratedDerivWithin n (f * g) I x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
        iteratedDerivWithin k f I x * iteratedDerivWithin (n - k) g I x :=
  iteratedDerivWithin_mul hx hI hf hg

abbrev LeibnizRuleForHigherProductDerivatives := @exercise_7_3_10

theorem exercise_7_3_8 (hx : x ∈ I) (hI : UniqueDiffOn ℝ I)
    (hf : ContDiffWithinAt ℝ 2 f I x) (hg : ContDiffWithinAt ℝ 2 g I x) :
    iteratedDerivWithin 2 (f * g) I x =
      iteratedDerivWithin 2 f I x * g x + 2 * derivWithin f I x * derivWithin g I x +
        f x * iteratedDerivWithin 2 g I x := by
  rw [exercise_7_3_10 2 hx hI hf hg, Finset.sum_range_succ _ 2,
    Finset.sum_range_succ _ 1, Finset.sum_range_one]
  norm_num [Nat.choose] <;> ring

abbrev SecondDerivativeOfProductOnDomain := @exercise_7_3_8

theorem exercise_7_3_9 (hx : x ∈ I) (hI : UniqueDiffOn ℝ I)
    (hf : ContDiffWithinAt ℝ 3 f I x) (hg : ContDiffWithinAt ℝ 3 g I x) :
    iteratedDerivWithin 3 (f * g) I x =
      iteratedDerivWithin 3 f I x * g x +
        3 * iteratedDerivWithin 2 f I x * derivWithin g I x +
        3 * derivWithin f I x * iteratedDerivWithin 2 g I x +
        f x * iteratedDerivWithin 3 g I x := by
  rw [exercise_7_3_10 3 hx hI hf hg, Finset.sum_range_succ _ 3,
    Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_one]
  norm_num [Nat.choose] <;> ring

abbrev ThirdDerivativeOfProductOnDomain := @exercise_7_3_9

theorem note_172 (n : ℕ) (hx : x ∈ I) (hI : UniqueDiffOn ℝ I)
    (hf : ContDiffWithinAt ℝ n f I x) (hg : ContDiffWithinAt ℝ n g I x) :
    iteratedDerivWithin n (f * g) I x =
      ∑ k ∈ Finset.range (n + 1),
        (n.factorial : ℝ) / ((k.factorial : ℝ) * (n - k).factorial) *
          iteratedDerivWithin k f I x * iteratedDerivWithin (n - k) g I x := by
  rw [exercise_7_3_10 n hx hI hf hg]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hc : (n.choose k : ℝ) = (n.factorial : ℝ) / ((k.factorial : ℝ) * (n - k).factorial) := by
    have hk₁ : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk₂ : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [eq_div_iff (mul_ne_zero hk₁ hk₂), ← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [hc]

abbrev FactorialCoefficientsInLeibnizRule := @note_172

end Bruckner.ElementaryRealAnalysis.Chapter07
