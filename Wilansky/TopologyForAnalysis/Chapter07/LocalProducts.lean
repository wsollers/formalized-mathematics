import Wilansky.TopologyForAnalysis.Chapter07.Products
import Wilansky.TopologyForAnalysis.Chapter05.LocalCompactness

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Set Function Topology TopologicalSpace Filter Chapter05 Chapter06
variable {I : Type*} {spaces : I → Type*} [∀ i, TopologicalSpace (spaces i)]

private theorem finiteNoncompact {K : Set (∀ i, spaces i)} (compact : IsCompact K)
    (large : (interior K).Nonempty) : {i | ¬ CompactSpace (spaces i)}.Finite := by
  apply (theorem_6_4_4 isOpen_interior large).subset
  intro i fails full
  apply fails
  apply isCompact_univ_iff.1
  have onto : eval i '' K = univ := eq_univ_of_univ_subset (by
    rw [← full]; exact image_mono interior_subset)
  rw [← onto]
  exact compact.image (continuous_apply i)

theorem problem_7_4_107_a [Infinite I] (noncompact : ∀ i, ¬ CompactSpace (spaces i))
    {K : Set (∀ i, spaces i)} (compact : IsCompact K) : interior K = ∅ := by
  by_contra different
  have finite := finiteNoncompact compact (nonempty_iff_ne_empty.2 different)
  exact infinite_univ (finite.subset (fun i _ => noncompact i))
abbrev CompactSetsInNoncompactProductHaveEmptyInterior := @problem_7_4_107_a

theorem problem_7_4_107_b [Infinite I] (noncompact : ∀ i, ¬ CompactSpace (spaces i)) :
    ¬ LocallyCompactSpace (∀ i, spaces i) := by
  have inhabitants (i : I) : Nonempty (spaces i) := by
    by_contra! empty
    exact noncompact i inferInstance
  let x := fun i => Classical.choice (inhabitants i)
  intro localSpace
  obtain ⟨K, near, _, compact⟩ := local_compact_nhds (show univ ∈ 𝓝 x from univ_mem)
  have inside := mem_interior_iff_mem_nhds.2 near
  rw [problem_7_4_107_a noncompact compact] at inside
  exact inside
abbrev InfiniteNoncompactProductNotLocallyCompact := @problem_7_4_107_b

theorem problem_7_4_108_corrected [∀ i, Nonempty (spaces i)] :
    LocallyCompactSpace (∀ i, spaces i) ↔
      (∀ i, LocallyCompactSpace (spaces i)) ∧ {i | ¬ CompactSpace (spaces i)}.Finite := by
  classical
  constructor
  · intro localSpace
    let x : ∀ i, spaces i := Classical.arbitrary _
    obtain ⟨K, near, _, compact⟩ := local_compact_nhds (show univ ∈ 𝓝 x from univ_mem)
    exact ⟨fun i => problem_6_7_102_local (A := spaces) i,
      finiteNoncompact compact ⟨x, mem_interior_iff_mem_nhds.2 near⟩⟩
  rintro ⟨localFactors, finite⟩
  constructor
  intro x U near
  rw [nhds_pi, Filter.mem_pi] at near
  obtain ⟨indices, few, sides, neighborhoods, inside⟩ := near
  choose pieces around smaller compact using fun i =>
    LocallyCompactSpace.local_compact_nhds (x i) (sides i) (neighborhoods i)
  let support := indices ∪ {i | ¬ CompactSpace (spaces i)}
  refine ⟨support.pi pieces, (set_pi_mem_nhds_iff (few.union finite) _).2 (fun i _ => around i),
    fun y member => inside (fun i selected => smaller i (member i (.inl selected))), ?_⟩
  rw [← Set.univ_pi_ite]
  apply isCompact_univ_pi
  intro i
  by_cases selected : i ∈ support
  · rw [if_pos selected]; exact compact i
  · rw [if_neg selected]
    exact isCompact_univ_iff.2 (Classical.byContradiction fun fails => selected (.inr fails))
abbrev LocalCompactnessOfInhabitedProduct := @problem_7_4_108_corrected

private def emptyFactor (b : Bool) := if b then Empty else ↥(range ((↑) : ℚ → ℝ))
private def factorTopology : ∀ b, TopologicalSpace (emptyFactor b)
  | false => (inferInstance : TopologicalSpace ↥(range ((↑) : ℚ → ℝ)))
  | true => (inferInstance : TopologicalSpace Empty)

theorem problem_7_4_108_counterexample :
    ∃ (family : Bool → Type) (_ : ∀ i, TopologicalSpace (family i)),
      LocallyCompactSpace (∀ i, family i) ∧ ¬ LocallyCompactSpace (family false) := by
  letI := factorTopology
  haveI : IsEmpty (∀ i, emptyFactor i) := ⟨fun f => Empty.elim (f true)⟩
  refine ⟨emptyFactor, factorTopology, ⟨fun x => isEmptyElim x⟩, ?_⟩
  exact p104_l51.2
abbrev EmptyProductCarrierMasksBadFactor := problem_7_4_108_counterexample

end Wilansky.TopologyForAnalysis.Chapter07
