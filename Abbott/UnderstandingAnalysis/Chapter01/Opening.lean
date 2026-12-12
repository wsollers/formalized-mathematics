import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Real.Irrational

/-! The opening claims on printed page 1, including Theorem 1.1.1. -/
namespace Abbott.UnderstandingAnalysis.Chapter01

theorem theorem_P014L021 : {p : ℕ | Nat.Prime p}.Infinite :=
  Nat.infinite_setOf_prime
abbrev InfinitelyManyPrimes := theorem_P014L021

theorem theorem_P014L024 : Irrational (Real.sqrt 2) := irrational_sqrt_two
abbrev SquareRootTwoIsIrrational := theorem_P014L024

theorem theorem_1_1_1 (q : ℚ) : q ^ 2 ≠ 2 := by
  intro h
  have hs : IsSquare (2 : ℚ) := ⟨q, by simpa [pow_two] using h.symm⟩
  have hn : ¬ IsSquare (2 : ℚ) :=
    (irrational_sqrt_ratCast_iff_of_nonneg (q := 2) (by norm_num)).mp
      (by simpa using irrational_sqrt_two)
  exact hn hs
abbrev NoRationalSquareIsTwo := theorem_1_1_1

/-- The integer-fraction description uses a nonzero denominator. -/
theorem definition_P014L031 (r : ℚ) :
    ∃ p q : ℤ, q ≠ 0 ∧ r = (p : ℚ) / q := by
  exact Rat.exists.mp ⟨r, rfl⟩
abbrev RationalAsIntegerFraction := definition_P014L031

end Abbott.UnderstandingAnalysis.Chapter01
