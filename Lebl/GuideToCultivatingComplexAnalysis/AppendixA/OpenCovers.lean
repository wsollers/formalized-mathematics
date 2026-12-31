import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.Cauchy

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA

universe u
variable {X : Type u} [MetricSpace X]

/-- The sets of an open cover are open in the ambient space. -/
def p251_l12 {ι : Type*} (K : Set X) (U : ι → Set X) : Prop :=
  (∀ i, IsOpen (U i)) ∧ K ⊆ ⋃ i, U i
abbrev AmbientOpenCover := @p251_l12 -- 251:12-13

/-- Definition A.4.7. To compare with filter compactness, use
points missed by each finite family. Conversely, if a filter
on K had no cluster point in K, the complements of closures
of its sets would cover K. -/
theorem definition_A_4_7 {K : Set X} :
    IsCompact K ↔ ∀ {ι : Type u} (U : ι → Set X), AmbientOpenCover K U →
      ∃ t : Finset ι, K ⊆ ⋃ i ∈ t, U i := by
  classical
  constructor
  · rintro compact ι U ⟨openSets, cover⟩
    by_contra noFinite
    have missed (t : Finset ι) : ∃ x ∈ K, x ∉ ⋃ i ∈ t, U i :=
      Set.not_subset.mp fun covers => noFinite ⟨t, covers⟩
    choose x member outside using missed
    have supported : Filter.map x Filter.atTop ≤ Filter.principal K :=
      Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.univ_mem' member))
    obtain ⟨p, inSet, cluster⟩ := compact supported
    obtain ⟨i, inside⟩ := Set.mem_iUnion.mp (cover inSet)
    have often := clusterPt_iff_frequently.mp cluster (U i) ((openSets i).mem_nhds inside)
    obtain ⟨t, larger, hit⟩ := Filter.frequently_atTop.mp
      (Filter.frequently_map.mp often) {i}
    exact outside t (Set.mem_iUnion₂.mpr ⟨i, larger (Finset.mem_singleton_self i), hit⟩)
  · intro finite F proper supported
    by_contra noCluster
    let indices := {A : Set X // A ∈ F}
    let U (i : indices) := (closure i.val)ᶜ
    have cover : AmbientOpenCover K U := by
      refine ⟨fun i => (ClosureProperties i.val).1.isOpen_compl, ?_⟩
      intro p member
      by_contra missed
      refine noCluster ⟨p, member, clusterPt_iff_forall_mem_closure.mpr ?_⟩
      intro A belongs
      by_contra outside
      exact missed (Set.mem_iUnion.mpr ⟨⟨A, belongs⟩, outside⟩)
    obtain ⟨t, covers⟩ := finite U cover
    have common : (⋂ i ∈ t, i.val) ∈ F :=
      (Filter.biInter_finset_mem t).mpr fun i _ => i.property
    obtain ⟨p, member, shared⟩ := proper.nonempty_of_mem
      (Filter.inter_mem (Filter.le_principal_iff.mp supported) common)
    obtain ⟨i, chosen, outside⟩ := Set.mem_iUnion₂.mp (covers member)
    exact outside ((ClosureProperties i.val).2.1 (Set.mem_iInter₂.mp shared i chosen))
abbrev FiniteSubcoverCriterion := @definition_A_4_7 -- 251:4-13

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
