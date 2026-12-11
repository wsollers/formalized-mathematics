import Kaplansky.SetTheoryAndMetricSpaces.Section5_3.CompactBasics
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.LocallyFinite
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section6_1
open Set Filter TopologicalSpace
open scoped Topology
universe u v

theorem exercise_1 (α : Type u) (β : Type v) [MetricSpace α] [MetricSpace β] :
    IsOpenMap (Prod.fst : α × β → α) := isOpenMap_fst
abbrev ProjectionOpen := exercise_1

theorem exercise_2 (α : Type u) [MetricSpace α] :
    (CompactSpace α ↔ IsClosedMap (Prod.snd : α × ℝ → ℝ)) ∧
    (CompactSpace α → ∀ (β : Type v) [MetricSpace β], IsClosedMap (Prod.snd : α × β → β)) := by
  have forward : CompactSpace α → ∀ (β : Type v) [MetricSpace β],
      IsClosedMap (Prod.snd : α × β → β) := by
    intro h β _
    letI := h
    exact isClosedMap_snd_of_compactSpace
  refine ⟨⟨?_, ?_⟩, forward⟩
  · intro h
    letI := h
    exact isClosedMap_snd_of_compactSpace
  · intro hp
    apply (Section5_3.theorem_71 α).mpr
    intro F hc hn ha
    by_contra hne
    have hempty : ⋂ n, F n = ∅ := not_nonempty_iff_eq_empty.mp hne
    have hl : LocallyFinite F := by
      intro x
      have hex : ∃ n, x ∉ F n := by
        by_contra h
        have hx : x ∈ ⋂ n, F n := mem_iInter.mpr (fun n => by simpa using not_exists.mp h n)
        rw [hempty] at hx
        exact hx
      obtain ⟨n, hx⟩ := hex
      refine ⟨(F n)ᶜ, (hc n).isOpen_compl.mem_nhds hx, (finite_Iio n).subset ?_⟩
      intro k hk
      by_contra hkn
      obtain ⟨y, hy, hyn⟩ := hk
      exact hyn (ha (Nat.le_of_not_gt hkn) hy)
    let G : Set (α × ℝ) := ⋃ n, F n ×ˢ {(1 : ℝ) / (n + 1)}
    have hg : IsClosed G := (hl.prod_right _).isClosed_iUnion (fun n => (hc n).prod isClosed_singleton)
    have hm (n : ℕ) : (1 : ℝ)/(n+1) ∈ Prod.snd '' G := by
      obtain ⟨x, hx⟩ := hn n
      exact ⟨(x, 1/(n+1)), mem_iUnion.mpr ⟨n, hx, rfl⟩, rfl⟩
    have hz : (0 : ℝ) ∈ Prod.snd '' G := (hp G hg).mem_of_tendsto
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hm)
    obtain ⟨⟨x, y⟩, hxy, hy⟩ := hz
    obtain ⟨n, _, hn⟩ := mem_iUnion.mp hxy
    have hnz : (1 : ℝ)/(n+1) ≠ 0 := one_div_ne_zero (by positivity)
    exact hnz (hn ▸ hy)
abbrev CompactIffProjectionsClosed := exercise_2

end Kaplansky.SetTheoryAndMetricSpaces.Section6_1
