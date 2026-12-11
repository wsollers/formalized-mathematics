import Kaplansky.SetTheoryAndMetricSpaces.Section4_3.ClosedSets

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_3
open Set Filter
open scoped Topology
universe u

theorem exercise_12 (α : Type u) [MetricSpace α] :
    (∀ S : Set α, IsOpen S ∨ IsClosed S) ↔
      ({x : α | ¬IsOpen ({x} : Set α)} : Set α).Subsingleton := by
  classical
  constructor
  · intro hall x hx y hy
    by_contra hxy
    obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := t2_separation hxy
    have hcx : x ∈ closure (U \ {x}) := by
      rw [mem_closure_iff_nhdsWithin_neBot, sdiff_eq,
        nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU))]
      exact ⟨fun he => hx ((isOpen_singleton_iff_punctured_nhds x).mpr he)⟩
    let S : Set α := (U \ {x}) ∪ {y}
    have hxS : x ∉ S := by simp [S, hxy]
    have hnc : ¬IsClosed S := by
      intro hc
      exact hxS (hc.closure_subset (closure_mono (subset_union_left : U \ {x} ⊆ S) hcx))
    have ho : IsOpen S := (hall S).resolve_right hnc
    have he : S ∩ V = {y} := by
      ext z
      constructor
      · rintro ⟨hz, hzV⟩
        rcases hz with hz | hz
        · exact (Set.disjoint_left.mp hd hz.1 hzV).elim
        · exact hz
      · intro hz
        rcases mem_singleton_iff.mp hz with rfl
        exact ⟨Or.inr rfl, hyV⟩
    exact hy (he ▸ ho.inter hV)
  · intro h S
    have hopen (T : Set α) (ht : ∀ x ∈ T, IsOpen ({x} : Set α)) : IsOpen T := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      exact Filter.mem_of_superset ((ht x hx).mem_nhds rfl) (singleton_subset_iff.mpr hx)
    by_cases hs : ∃ x ∈ S, ¬IsOpen ({x} : Set α)
    · obtain ⟨x, hx, hnx⟩ := hs
      right
      apply isOpen_compl_iff.mp
      apply hopen
      intro y hy
      by_contra hny
      have he := h hnx hny
      exact hy (he ▸ hx)
    · left
      apply hopen
      intro x hx
      by_contra hn
      exact hs ⟨x, hx, hn⟩
abbrev EverySetOpenOrClosed := @exercise_12

end Kaplansky.SetTheoryAndMetricSpaces.Section4_3
