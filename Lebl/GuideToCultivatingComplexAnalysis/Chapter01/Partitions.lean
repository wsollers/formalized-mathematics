import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Plane

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter01
open Complex

namespace Riemann

/-- Ordered subdivisions of a closed interval. Adjacent subdivisions
can be combined at any common cut. A point contributes no area. -/
inductive Partition : ℝ → ℝ → Type
  | point (x : ℝ) : Partition x x
  | cell {x y : ℝ} (lt : x < y) : Partition x y
  | join {x y z : ℝ} (left : Partition x y) (right : Partition y z) : Partition x z

variable {a b δ : ℝ}

lemma Partition.le (p : Partition a b) : a ≤ b := by
  induction p with
  | point => exact le_rfl
  | cell h => exact h.le
  | join _ _ left right => exact left.trans right

def Partition.fine : {a b : ℝ} → Partition a b → ℝ → Prop
  | _, _, .point _, _ => True
  | a, b, .cell _, δ => b - a < δ
  | _, _, .join p q, δ => p.fine δ ∧ q.fine δ

def Partition.sum : {a b : ℝ} → Partition a b → (ℝ → ℝ → ℝ) → ℝ
  | _, _, .point _, _ => 0
  | a, b, .cell _, φ => φ a b * (b - a)
  | _, _, .join p q, φ => p.sum φ + q.sum φ

/-- Bisect until every interval has width less than δ. The induction
parameter bounds the width in units of δ. -/
lemma smallGrid (le : a ≤ b) (pos : 0 < δ) : ∃ p : Partition a b, p.fine δ := by
  obtain ⟨n, bound⟩ := exists_nat_gt ((b - a) / δ)
  rw [div_lt_iff₀ pos] at bound
  induction n generalizing a b with
  | zero => simp at bound; linarith
  | succ n ih =>
    by_cases short : b - a < δ
    · rcases le.eq_or_lt with eq | lt
      · subst b
        exact ⟨.point _, trivial⟩
      · exact ⟨.cell lt, short⟩
    rw [Nat.cast_succ] at bound
    have large : δ ≤ b - a := le_of_not_gt short
    have one : 1 ≤ (n : ℝ) := by
      have nonzero : n ≠ 0 := by
        intro eq
        rw [eq, Nat.cast_zero, zero_add, one_mul] at bound
        exact short bound
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr nonzero
    have enough : δ ≤ (n : ℝ) * δ := le_mul_of_one_le_left pos.le one
    obtain ⟨p, hp⟩ := ih (a := a) (b := (a+b)/2) (by linarith) (by linarith)
    obtain ⟨q, hq⟩ := ih (a := (a+b)/2) (b := b) (by linarith) (by linarith)
    exact ⟨p.join q, hp, hq⟩

end Riemann

open Riemann

/-- The right-endpoint Riemann sum estimate for Exercise 1.1.4.
Joining two subintervals calls for just the ordinary triangle inequality. -/
theorem p012_l84 {a b : ℝ} (p : Partition a b) (f : ℝ → ℂ) :
    ‖(p.sum (fun _ y => (f y).re) : ℂ) + I * p.sum (fun _ y => (f y).im)‖ ≤
      p.sum (fun _ y => ‖f y‖) := by
  induction p with
  | point => simp [Partition.sum]
  | @cell x y e =>
    simp only [Partition.sum, ofReal_mul, ← mul_assoc, ← add_mul, p009_l31]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr e)]
  | join p q i j =>
    simp only [Partition.sum, ofReal_add, mul_add]
    rw [add_add_add_comm]
    exact (norm_add_le _ _).trans (add_le_add i j)
abbrev RightTagTriangle := @p012_l84

end Lebl.GuideToCultivatingComplexAnalysis.Chapter01
