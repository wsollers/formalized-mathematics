import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section6_1
open Set
universe u v w

theorem separateContinuityInsufficient :
    (∀ {α : Type u} {β : Type v} {γ : Type w}, [MetricSpace α] → [MetricSpace β] →
      [MetricSpace γ] → ∀ f : α × β → γ, Continuous f →
      (∀ a, Continuous (fun b => f (a, b))) ∧ (∀ b, Continuous (fun a => f (a, b)))) ∧
    (∃ f : ℝ × ℝ → ℝ, (∀ a, Continuous (fun b => f (a, b))) ∧
      (∀ b, Continuous (fun a => f (a, b))) ∧ ¬ Continuous f) := by
  refine ⟨?_, ?_⟩
  · intro α β γ _ _ _ f hf
    exact ⟨fun _ => hf.comp (continuous_const.prodMk continuous_id),
      fun _ => hf.comp (continuous_id.prodMk continuous_const)⟩
  · let f : ℝ × ℝ → ℝ := fun p => p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)
    refine ⟨f, ?_, ?_, ?_⟩
    · intro a
      by_cases ha : a = 0
      · subst a; simpa [f] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
      · exact (continuous_const.mul continuous_id).div
          ((continuous_const.pow 2).add (continuous_id.pow 2))
          (fun b => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)))
    · intro b
      by_cases hb : b = 0
      · subst b; simpa [f] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
      · exact (continuous_id.mul continuous_const).div
          ((continuous_id.pow 2).add (continuous_const.pow 2))
          (fun a => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)))
    · intro hf
      obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := (0, 0))) (1/4) (by norm_num)
      have ht : δ / 2 ≠ 0 := ne_of_gt (by linarith)
      have hd : dist ((δ/2, δ/2) : ℝ × ℝ) (0, 0) < δ := by
        simp only [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (show 0 < δ/2 by linarith), max_self]
        linarith
      have he : f (δ/2, δ/2) = 1/2 := by
        dsimp [f]
        field_simp
        nlinarith [sq_pos_of_ne_zero ht]
      have hh := h hd
      rw [he] at hh
      norm_num [f, Real.dist_eq] at hh
abbrev SeparateContinuityInsufficient := separateContinuityInsufficient
end Kaplansky.SetTheoryAndMetricSpaces.Section6_1

