import Wilansky.TopologyForAnalysis.Appendix.CountableBases
import Wilansky.TopologyForAnalysis.Appendix.Images
import Wilansky.TopologyForAnalysis.Chapter06.Quotients

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {q : X → Y}

-- The pieces are the fibers of the projection. Every piece meeting V
-- must lie wholly inside U; V itself need not be saturated.
structure CompactDecomposition (q : X → Y) : Prop where
  quotient : IsQuotientMap q
  compact : ∀ y, IsCompact (q ⁻¹' {y})
  upper : ∀ y (U : Set X), IsOpen U → q ⁻¹' {y} ⊆ U →
    ∃ V, IsOpen V ∧ q ⁻¹' {y} ⊆ V ∧ ∀ x ∈ V, q ⁻¹' {q x} ⊆ U

theorem CompactDecomposition.proper (pieces : CompactDecomposition q) : IsProperMap q := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨pieces.quotient.continuous,?_,pieces.compact⟩
  intro F closed
  apply (Chapter06.problem_6_5_4 pieces.quotient (q '' F)).mpr
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x outside
  have misses : q ⁻¹' {q x} ⊆ Fᶜ := fun z same member => outside ⟨z,member,same⟩
  obtain ⟨V,opened,contains,small⟩ := pieces.upper (q x) _ closed.isOpen_compl misses
  refine mem_of_superset (opened.mem_nhds (contains (show x ∈ q ⁻¹' {q x} from rfl))) ?_
  rintro z inside ⟨w,member,same⟩
  exact small z inside same member

theorem p367_l40 [LocallyCompactSpace X] (pieces : CompactDecomposition q) :
    LocallyCompactSpace Y := by
  constructor
  intro y N near
  obtain ⟨U,inside,opened,member⟩ := mem_nhds_iff.mp near
  obtain ⟨K,compact,around,bound⟩ := exists_compact_between (pieces.compact y)
    (opened.preimage pieces.quotient.continuous) (preimage_mono (singleton_subset_iff.mpr member))
  refine ⟨q '' K,?_,image_subset_iff.mpr (bound.trans (preimage_mono inside)),
    compact.image pieces.quotient.continuous⟩
  have hit : y ∈ (q '' (interior K)ᶜ)ᶜ := by
    rintro ⟨x,outside,rfl⟩
    exact outside (around rfl)
  apply mem_of_superset
    ((pieces.proper.isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds hit)
  intro z h
  obtain ⟨x,rfl⟩ := pieces.quotient.surjective z
  exact ⟨x,interior_subset (by by_contra outside; exact h ⟨x,outside,rfl⟩),rfl⟩
abbrev CompactDecompositionPreservesLocalCompactness := @p367_l40

theorem p375_l29 [RegularSpace X] (pieces : CompactDecomposition q) : RegularSpace Y :=
  p375_l08 pieces.proper pieces.quotient.surjective
abbrev CompactDecompositionPreservesRegularity := @p375_l29

theorem p377_l28 [SecondCountableTopology X] (pieces : CompactDecomposition q) :
    SecondCountableTopology Y :=
  p377_l15 pieces.proper pieces.quotient.surjective
abbrev CompactDecompositionPreservesSecondCountability := @p377_l28

theorem p381_l60 [T2Space X] (pieces : CompactDecomposition q) : T2Space Y :=
  p381_l35 pieces.proper pieces.quotient.surjective
abbrev CompactDecompositionPreservesHausdorffness := @p381_l60

end Wilansky.TopologyForAnalysis.Appendix
