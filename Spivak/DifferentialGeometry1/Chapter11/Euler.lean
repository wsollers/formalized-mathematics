import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter11
open Finset

/-- The coordinate simplex cut out by nonnegative coordinates with sum at most one. -/
def p441_l06 (n : ℕ) : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}
abbrev StandardSimplex := @p441_l06

/-- Face obtained by forcing the indicated coordinates to vanish. -/
def p441_l12 {n : ℕ} (s : Set (Fin n)) := {x ∈ StandardSimplex n | ∀ i ∈ s, x i = 0}
abbrev CoordinateFace := @p441_l12

/-- Euler characteristic as the alternating count of Betti numbers through degree n. -/
def p443_l10 (n : ℕ) (b : ℕ → ℕ) : ℤ := ∑ i ∈ range (n + 1), (-1 : ℤ) ^ i * b i
abbrev AlternatingCount := @p443_l10

/-- Corollary 6 · The tetrahedron has the asserted Euler count. -/
theorem p444_l23 : (4 : ℤ) - 6 + 4 = 2 := by decide
abbrev Tetrahedron := @p444_l23

/-- Corollary 25 · Symmetric counts in odd dimension cancel pairwise. -/
theorem p456_l20 (m : ℕ) (b : ℕ → ℕ) (h : ∀ i ≤ 2 * m + 1, b (2 * m + 1 - i) = b i) :
    AlternatingCount (2 * m + 1) b = 0 := by
  let f : ℕ → ℤ := fun i => (-1 : ℤ) ^ i * b i
  let n := 2 * m + 1
  have he : (∑ i ∈ range (n + 1), f i) = - ∑ i ∈ range (n + 1), f i := by
    rw [← Finset.sum_neg_distrib]
    exact (sum_range_reflect f (n + 1)).symm.trans (by
      apply sum_congr rfl
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hs : (-1 : ℤ) ^ (n - i) = -(-1 : ℤ) ^ i := by
        have hm : (-1 : ℤ) ^ (n - i) * (-1) ^ i = -1 := by
          rw [← pow_add, Nat.sub_add_cancel hi']
          simp [n, pow_add, pow_mul]
        calc
          _ = ((-1 : ℤ) ^ (n - i) * (-1) ^ i) * (-1) ^ i := by
            rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
          _ = _ := by rw [hm, neg_one_mul]
      change (-1 : ℤ) ^ (n - i) * b (n - i) = -((-1 : ℤ) ^ i * b i)
      rw [hs, show b (n - i) = b i from h i hi', neg_mul])
  change (∑ i ∈ range (n + 1), f i) = 0
  omega
abbrev OddEulerCancellation := @p456_l20

end Spivak.DifferentialGeometry1.Chapter11
