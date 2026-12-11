import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section6_1
open Set Filter TopologicalSpace
open scoped Topology
universe u v

theorem exercise_3 :
    (∀ {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β]
      (f : α → β), Continuous f → IsClosed {p : α × β | f p.1 = p.2}) ∧
    (∀ {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β] [CompactSpace β]
      (f : α → β), IsClosed {p : α × β | f p.1 = p.2} → Continuous f) ∧
    (∃ f : ℝ → ℝ, IsClosed {p : ℝ × ℝ | f p.1 = p.2} ∧ ¬ Continuous f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β _ _ f hf
    exact isClosed_eq (hf.comp continuous_fst) continuous_snd
  · intro α β _ _ _ f hg
    apply continuous_iff_isClosed.mpr
    intro C hc
    have he : f ⁻¹' C = Prod.fst '' ({p : α × β | f p.1 = p.2} ∩ Prod.snd ⁻¹' C) := by
      ext x
      constructor
      · intro hx
        exact ⟨(x, f x), ⟨rfl, hx⟩, rfl⟩
      · rintro ⟨⟨a,b⟩, ⟨hab,hb⟩, rfl⟩
        change f a ∈ C
        change f a = b at hab
        change b ∈ C at hb
        simpa only [hab] using hb
    rw [he]
    exact isClosedMap_fst_of_compactSpace _ (hg.inter (hc.preimage continuous_snd))
  · refine ⟨fun x => x⁻¹, ?_, ?_⟩
    · have he : {p : ℝ × ℝ | p.1⁻¹ = p.2} = {(0,0)} ∪ {p | p.1 * p.2 = 1} := by
        ext ⟨x,y⟩
        change x⁻¹ = y ↔ (x,y) = (0,0) ∨ x*y=1
        by_cases hx : x = 0
        · subst x; simp [eq_comm]
        · constructor
          · intro hy
            exact Or.inr (by rw [← hy]; exact mul_inv_cancel₀ hx)
          · rintro (h | h)
            · exact False.elim (hx (congrArg Prod.fst h))
            · apply (mul_left_cancel₀ hx)
              rw [mul_inv_cancel₀ hx, h]
      rw [he]
      exact isClosed_singleton.union (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const)
    · intro h
      have hh := (h.tendsto (0 : ℝ)).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
      simp only [Function.comp_def, inv_inv, inv_zero] at hh
      exact not_tendsto_nhds_of_tendsto_atTop tendsto_id 0 hh
abbrev ClosedGraphCriterion := exercise_3

theorem exercise_4 (α : Type u) [MetricSpace α] :
    IsClosed {p : α × α | p.1 = p.2} := isClosed_eq continuous_fst continuous_snd
abbrev DiagonalClosed := exercise_4
end Kaplansky.SetTheoryAndMetricSpaces.Section6_1


