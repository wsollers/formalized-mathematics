import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section6_2
open Function Filter
open scoped Topology NNReal
universe u

abbrev fixedPoint {α : Type u} (f : α → α) (x : α) := Function.IsFixedPt f x
abbrev FixedPoint := @fixedPoint
abbrev strictContraction {α : Type u} [MetricSpace α] (K : ℝ≥0) (f : α → α) := ContractingWith K f
abbrev StrictContraction := @strictContraction

theorem theorem_77 {α : Type u} [MetricSpace α] [CompleteSpace α] [Nonempty α]
    (f : α → α) (k : ℝ) (hk : k < 1)
    (hf : ∀ x y, dist (f x) (f y) ≤ k * dist x y) : ∃! x, IsFixedPt f x := by
  let K : ℝ≥0 := ⟨max k 0, le_max_right _ _⟩
  have hc : ContractingWith K f := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · change max k 0 < 1
      exact max_lt hk zero_lt_one
    · intro x y
      exact (hf x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  exact ⟨hc.fixedPoint f, hc.fixedPoint_isFixedPt, fun y hy => hc.fixedPoint_unique hy⟩
abbrev ContractionHasUniqueFixedPoint := @theorem_77
end Kaplansky.SetTheoryAndMetricSpaces.Section6_2
