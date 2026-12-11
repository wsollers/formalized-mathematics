import Mathlib.GroupTheory.Finiteness
import Mathlib.Order.Zorn
import Mathlib.Order.Atoms
import Mathlib.Data.Set.Finite.Lattice

namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix2
universe u

theorem properSubgroupContainedInMaximal {G : Type u} [Group G] [Group.FG G]
    (H : Subgroup G) (hH : H ≠ ⊤) : ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M := by
  classical
  obtain ⟨S,hS,hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  obtain ⟨M,hHM,hM⟩ := zorn_le_nonempty₀ {K : Subgroup G | K ≠ ⊤} (by
    intro C hC hc K hK
    refine ⟨sSup C,?_,fun L hL => le_sSup hL⟩
    intro htop
    have hsub : (hfin.toFinset : Set G) ⊆ ⋃ L ∈ C, (L : Set G) := by
      intro x hx
      have hx' : x ∈ sSup C := htop ▸ Subgroup.mem_top x
      obtain ⟨L,hL,hxL⟩ := (Subgroup.mem_sSup_of_directedOn ⟨K,hK⟩ hc.directedOn).mp hx'
      exact Set.mem_iUnion.mpr ⟨L,Set.mem_iUnion.mpr ⟨hL,hxL⟩⟩
    obtain ⟨L,hL,hSL⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
      (f := fun L : Subgroup G => (L : Set G)) ⟨K,hK⟩ hc.directedOn hsub
    have htopL : (⊤ : Subgroup G) ≤ L := by
      rw [← hS]
      exact (Subgroup.closure_le (K := L)).mpr (by simpa only [Set.Finite.coe_toFinset] using hSL)
    exact hC hL (top_le_iff.mp htopL)) H hH
  refine ⟨M,⟨hM.1,?_⟩,hHM⟩
  intro N hMN
  by_contra hN
  exact (not_le_of_gt hMN) (hM.2 hN hMN.le)
abbrev ProperSubgroupContainedInMaximal := @properSubgroupContainedInMaximal
end Kaplansky.SetTheoryAndMetricSpaces.Appendix2
