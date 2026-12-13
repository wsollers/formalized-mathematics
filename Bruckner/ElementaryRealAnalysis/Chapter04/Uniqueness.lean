import Bruckner.ElementaryRealAnalysis.Chapter04.CosineUniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §4.1. The constant is separate; the two sequences start at frequency one.
The quantifier over points is outside the ordered limit. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Chapter03 Real

noncomputable section

abbrev p239_l09 (a b : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  a n * cos (((n : ℝ) + 1) * x) + b n * sin (((n : ℝ) + 1) * x)

abbrev TrigonometricTerm := p239_l09

def p239_l20 (E : Set ℝ) : Prop :=
  ∀ (c : ℝ) (a b : ℕ → ℝ),
    (∀ x ∉ E, OrderedSum (TrigonometricTerm a b x) (-(c / 2))) →
      c = 0 ∧ (∀ n, a n = 0) ∧ ∀ n, b n = 0

abbrev TrigonometricUniquenessSet := p239_l20

private theorem evenPart (a b : ℕ → ℝ) (x h : ℝ) :
    (fun n => (1 / 2 : ℝ) * (TrigonometricTerm a b (x + h) n +
      TrigonometricTerm a b (x - h) n)) =
    (fun n => TrigonometricTerm a b x n * cos (((n : ℝ) + 1) * h)) := by
  funext n
  simp only [TrigonometricTerm, p239_l09, mul_add, mul_sub, cos_add, cos_sub, sin_add, sin_sub]
  ring

/-- Symmetrizing about every center reduces the real problem to cosine series.
No rearrangement or exchange of a limit and an integral is needed here. -/
theorem p239_l17_reduction :
    TrigonometricUniquenessSet ∅ ↔
      ∀ (a : ℕ → ℝ) (s : ℝ),
        (∀ x : ℝ, OrderedSum (fun n => a n * cos (((n : ℝ) + 1) * x)) s) →
          s = 0 ∧ ∀ n, a n = 0 := by
  constructor
  · intro hu a s h
    have hz := hu (-2 * s) a (fun _ => 0) (fun x _ => by
      unfold TrigonometricTerm p239_l09
      simpa only [zero_mul, add_zero,
        show -(-2 * s / 2) = s by ring] using h x)
    exact ⟨by linarith [hz.1], hz.2.1⟩
  · intro hu c a b h
    have hs (x : ℝ) : -(c / 2) = 0 ∧ ∀ n, TrigonometricTerm a b x n = 0 := by
      apply hu
      intro t
      have ht := theorem_3_9 (theorem_3_8 (h (x + t) (Set.notMem_empty _))
        (h (x - t) (Set.notMem_empty _))) (1 / 2)
      rw [evenPart, show (1 / 2 : ℝ) * (-(c / 2) + -(c / 2)) = -(c / 2) by ring] at ht
      exact ht
    refine ⟨by linarith [(hs 0).1], fun n => ?_, fun n => ?_⟩
    · simpa [TrigonometricTerm, p239_l09] using (hs 0).2 n
    · have hn : (n : ℝ) + 1 ≠ 0 := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one).ne'
      simpa only [TrigonometricTerm, p239_l09, mul_div_cancel₀ _ hn, cos_pi_div_two,
        sin_pi_div_two, mul_zero, mul_one, zero_add] using (hs ((π / 2) / (n + 1 : ℝ))).2 n

abbrev TrigonometricUniquenessIffCosineRigidity := p239_l17_reduction

theorem p239_l17 : TrigonometricUniquenessSet ∅ := by
  exact p239_l17_reduction.mpr fun _ _ h => cosine_uniqueness h

abbrev CantorTrigonometricUniqueness := p239_l17

end

end Bruckner.ElementaryRealAnalysis.Chapter04
