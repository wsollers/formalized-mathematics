import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.PNat.Defs
import Mathlib.Tactic.NormNum

/-! Exercise A.2.4 and Note 387: domains and dependence on representations. -/

namespace Bruckner.ElementaryRealAnalysis.AppendixA

open Set

theorem exercise_A_2_4_a :
    {x : ℝ | 0 ≤ 1 - x ∧ Real.sqrt (1 - x) ≠ 0} = Iio 1 ∧
    ∃ f : Iio (1 : ℝ) → ℝ, ∀ x, f x = 1 / Real.sqrt (1 - x.val) := by
  constructor
  · ext x
    rw [Set.mem_setOf, Set.mem_Iio, Real.sqrt_ne_zero', sub_pos]
    exact ⟨And.right, fun h => ⟨sub_nonneg.mpr h.le, h⟩⟩
  · exact ⟨fun x => 1 / Real.sqrt (1 - x.val), fun _ => rfl⟩
abbrev ReciprocalSquareRootDomain := exercise_A_2_4_a

theorem exercise_A_2_4_b :
    ∃ f : ℝ → ℝ, ∀ x : ℝ, ((∃ r : ℚ, (r : ℝ) = x) → f x = x) ∧
      ((¬ ∃ r : ℚ, (r : ℝ) = x) → f x = -x) := by
  classical
  exact ⟨fun x => if ∃ r : ℚ, (r : ℝ) = x then x else -x,
    fun _ => ⟨fun h => if_pos h, fun h => if_neg h⟩⟩
abbrev RationalSignRule := exercise_A_2_4_b

private theorem splitDecimal (a b : Fin 10) :
    Real.ofDigits (fun i : ℕ => if i = 0 then a else b) =
      (a.val : ℝ) * (10 : ℝ)⁻¹ + (10 : ℝ)⁻¹ * Real.ofDigits (fun _ => b) := by
  rw [Real.ofDigits_eq_sum_add_ofDigits _ 1]
  simp [Real.ofDigitsTerm]

private theorem zeroTail : Real.ofDigits (fun _ => (0 : Fin 10)) = 0 := by
  simp [Real.ofDigits, Real.ofDigitsTerm]

private theorem nineTail : Real.ofDigits (fun _ => (9 : Fin 10)) = 1 := by
  exact Real.ofDigits_const_last_eq_one 9

theorem note_387 :
    Real.ofDigits (fun i : ℕ => if i = 0 then (5 : Fin 10) else 0) = 1 / 2 ∧
    Real.ofDigits (fun i : ℕ => if i = 0 then (4 : Fin 10) else 9) = 1 / 2 := by
  rw [splitDecimal, splitDecimal, zeroTail, nineTail]
  norm_num [Fin.val_ofNat]
abbrev HalfHasTwoDecimals := note_387

theorem exercise_A_2_4_c :
    ¬ ∃ f : ℝ → ℝ, ∀ d : ℕ → Fin 10,
      ((∃ i, d i = 9) → f (Real.ofDigits d) = 1) ∧
      ((∀ i, d i ≠ 9) → f (Real.ofDigits d) = 0) := by
  rintro ⟨f, hf⟩
  have h₀ := (hf (fun i => if i = 0 then 5 else 0)).2 (by
    intro i
    change (if i = 0 then (5 : Fin 10) else 0) ≠ 9
    split <;> decide)
  have h₁ := (hf (fun i => if i = 0 then 4 else 9)).1 ⟨1, rfl⟩
  rw [note_387.1] at h₀
  rw [note_387.2] at h₁
  exact zero_ne_one (h₀.symm.trans h₁)
abbrev NineOccurrenceIsAmbiguous := exercise_A_2_4_c

theorem exercise_A_2_4_d :
    ¬ ∃ f : ℝ → ℝ, ∀ d : ℕ → Fin 10,
      ((∃ i, d i = 7) → f (Real.ofDigits d) = 1) ∧
      ((∀ i, d i ≠ 7) → f (Real.ofDigits d) = 0) := by
  rintro ⟨f, hf⟩
  have h₁ := (hf (fun i => if i = 0 then 7 else 0)).1 ⟨0, rfl⟩
  have h₀ := (hf (fun i => if i = 0 then 6 else 9)).2 (by
    intro i
    change (if i = 0 then (6 : Fin 10) else 9) ≠ 7
    split <;> decide)
  have h :
      Real.ofDigits (fun i : ℕ => if i = 0 then (7 : Fin 10) else 0) =
      Real.ofDigits (fun i : ℕ => if i = 0 then (6 : Fin 10) else 9) := by
    rw [splitDecimal, splitDecimal, zeroTail, nineTail]
    norm_num [Fin.val_ofNat]
  rw [h] at h₁
  exact zero_ne_one (h₀.symm.trans h₁)
abbrev SevenOccurrenceIsAmbiguous := exercise_A_2_4_d

-- Use the floor-selected expansion instead of quantifying over every expansion.
theorem p974_l18_corrected (k : Fin 10) :
    ∃ f : Ico (0 : ℝ) 1 → ℝ, ∀ x : Ico (0 : ℝ) 1, Real.ofDigits (Real.digits x.val 10) = x.val ∧
      ((∃ i, Real.digits x.val 10 i = k) → f x = 1) ∧
      ((∀ i, Real.digits x.val 10 i ≠ k) → f x = 0) := by
  classical
  refine ⟨fun x => if ∃ i, Real.digits x.val 10 i = k then 1 else 0, ?_⟩
  intro x
  exact ⟨Real.ofDigits_digits (by decide) x.property, fun h => if_pos h,
    fun h => if_neg (by rintro ⟨i, hi⟩; exact h i hi)⟩
abbrev CanonicalDecimalIndicator := p974_l18_corrected

theorem exercise_A_2_4_e :
    ∃ f : ℕ+ → ℝ, ∀ n : ℕ+, (Nat.Prime n.val → f n = 1) ∧ (¬ Nat.Prime n.val → f n = 0) := by
  exact ⟨fun n => if Nat.Prime n.val then 1 else 0,
    fun _ => ⟨fun h => if_pos h, fun h => if_neg h⟩⟩
abbrev PrimeIndicatorOnCountingNumbers := exercise_A_2_4_e

theorem p990_l7 (n : ℕ+) : decide (Nat.Prime n.val) = true ↔ Nat.Prime n.val := by
  simp
abbrev PrimalityIsDecidable := p990_l7

end Bruckner.ElementaryRealAnalysis.AppendixA
