import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chapter 1, Example 1.1 and Remark 1.2

SRC-000281, printed page 2 / PDF 11, image-reviewed. The rational transformation
is the actual source construction, not a replacement using real square roots.
-/

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

theorem example_1_1 (p : ℚ) : p ^ 2 ≠ 2 := by
  intro hp
  have h : ¬ IsSquare (2 : ℚ) := by
    simpa using (Rat.isSquare_natCast_iff (n := 2)).not.mpr Nat.prime_two.not_isSquare
  exact h ⟨p, by nlinarith [hp]⟩

abbrev NoRationalSquareIsTwo := @example_1_1

def definition_P011L023 : Set ℚ := {p | 0 < p ∧ p ^ 2 < 2}
abbrev RationalsBelowSquareRootTwo := @definition_P011L023

def definition_P011L024 : Set ℚ := {p | 0 < p ∧ 2 < p ^ 2}
abbrev RationalsAboveSquareRootTwo := @definition_P011L024

def definition_P011L031 (p : ℚ) : ℚ := (2 * p + 2) / (p + 2)
abbrev RationalGapTransform := @definition_P011L031

theorem identity_P011L033 {p : ℚ} (hp : 0 < p) :
    RationalGapTransform p = p - (p ^ 2 - 2) / (p + 2) := by
  unfold RationalGapTransform definition_P011L031
  have h : p + 2 ≠ 0 := ne_of_gt (by linarith)
  field_simp
  ring

abbrev RationalGapTransformCorrection := @identity_P011L033

theorem identity_P011L037 {p : ℚ} (hp : 0 < p) :
    (RationalGapTransform p) ^ 2 - 2 = 2 * (p ^ 2 - 2) / (p + 2) ^ 2 := by
  unfold RationalGapTransform definition_P011L031
  have h : p + 2 ≠ 0 := ne_of_gt (by linarith)
  field_simp
  ring

abbrev RationalGapTransformSquare := @identity_P011L037

theorem claim_P011L041 {p : ℚ} (hp : p ∈ RationalsBelowSquareRootTwo) :
    p < RationalGapTransform p ∧ RationalGapTransform p ∈ RationalsBelowSquareRootTwo := by
  rcases hp with ⟨hp, hs⟩
  have hd : 0 < p + 2 := by linarith
  have ht : p < RationalGapTransform p := by
    change p < (2 * p + 2) / (p + 2)
    apply (lt_div_iff₀ hd).2
    nlinarith
  refine ⟨ht, lt_trans hp ht, ?_⟩
  have hn : 2 * (p ^ 2 - 2) / (p + 2) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hd)
  rw [← identity_P011L037 hp] at hn
  linarith

abbrev RationalGapTransformIncreasesBelow := @claim_P011L041

theorem claim_P011L044 {p : ℚ} (hp : p ∈ RationalsAboveSquareRootTwo) :
    RationalGapTransform p < p ∧ RationalGapTransform p ∈ RationalsAboveSquareRootTwo := by
  rcases hp with ⟨hp, hs⟩
  have hd : 0 < p + 2 := by linarith
  have ht : RationalGapTransform p < p := by
    change (2 * p + 2) / (p + 2) < p
    apply (div_lt_iff₀ hd).2
    nlinarith
  refine ⟨ht, div_pos (by linarith) hd, ?_⟩
  have hn : 0 < 2 * (p ^ 2 - 2) / (p + 2) ^ 2 :=
    div_pos (by linarith) (sq_pos_of_pos hd)
  rw [← identity_P011L037 hp] at hn
  linarith

abbrev RationalGapTransformDecreasesAbove := @claim_P011L044

theorem claim_P011L028 : ∀ p ∈ RationalsBelowSquareRootTwo,
    ∃ q ∈ RationalsBelowSquareRootTwo, p < q := by
  intro p hp
  exact ⟨RationalGapTransform p, (claim_P011L041 hp).2, (claim_P011L041 hp).1⟩

abbrev RationalsBelowSquareRootTwoHaveNoLargest := @claim_P011L028

theorem claim_P011L029 : ∀ p ∈ RationalsAboveSquareRootTwo,
    ∃ q ∈ RationalsAboveSquareRootTwo, q < p := by
  intro p hp
  exact ⟨RationalGapTransform p, (claim_P011L044 hp).2, (claim_P011L044 hp).1⟩

abbrev RationalsAboveSquareRootTwoHaveNoSmallest := @claim_P011L029

theorem remark_1_2 {r s : ℚ} (h : r < s) :
    r < (r + s) / 2 ∧ (r + s) / 2 < s := by
  constructor <;> linarith

abbrev RationalMidpointStrictlyBetween := @remark_1_2

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter01
