import Wilansky.TopologyForAnalysis.Appendix.CountableCovers
import Wilansky.TopologyForAnalysis.Appendix.Separation
import Wilansky.TopologyForAnalysis.Chapter06.FactorProperties
import Wilansky.TopologyForAnalysis.Chapter08.Boundedness
import Wilansky.TopologyForAnalysis.Chapter14.FineCompleteness
import Wilansky.TopologyForAnalysis.Chapter14.Sequences

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter03 Chapter04 Chapter05 Chapter08
variable {X ι : Type*} [TopologicalSpace X]

-- `[R0Space X]` added because of Errata Wilansky-084.
theorem p376_l26_corrected [R0Space X] (hemi : Hemicompact X) : SigmaCompactSpace X := by
  obtain ⟨family,small,valid,dominates⟩ := hemi
  refine SigmaCompactSpace.of_countable family small (fun K member => (valid member).2)
    (eq_univ_of_forall fun x => ?_)
  obtain ⟨K,member,bound⟩ := dominates (closure {x})
    ⟨isClosed_closure,isCompact_closure_singleton⟩
  exact mem_sUnion.mpr ⟨K,member,bound (subset_closure rfl)⟩
abbrev SymmetricHemicompactSpacesSigmaCompact := @p376_l26_corrected

theorem p370_l53 [RegularSpace X] (hemi : Hemicompact X) : NormalSpace X := by
  haveI := p376_l26_corrected hemi
  exact theorem_5_3_5.1
abbrev RegularHemicompactSpacesNormal := @p370_l53

theorem p367_l21 [RegularSpace X] [FirstCountableTopology X] (hemi : Hemicompact X) :
    LocallyCompactSpace X := by
  apply (p104_l42 X (.inr inferInstance)).1.mpr
  constructor
  intro x
  obtain ⟨V,shrinks,around,basis⟩ := problem_3_1_7 (inferInstance : FirstCountableAt x)
  obtain ⟨W,_,near,refines⟩ := problem_3_1_7 (problem_8_1_113_a.mp hemi)
  choose K valid inside using fun n =>
    OnePoint.hasBasis_nhds_infty.mem_iff.mp (near _ (mem_range_self n))
  by_contra noNeighborhood
  have escapes (n : ℕ) : ∃ y ∈ V n, y ∉ K n := by
    by_contra! contained
    exact noNeighborhood ⟨_,(valid n).2,mem_of_superset (around _ (mem_range_self n)) contained⟩
  choose sequence visits outside using escapes
  have converges : Tendsto sequence atTop (𝓝 x) := by
    intro N neighborhood
    obtain ⟨_,⟨n,rfl⟩,smaller⟩ := basis N neighborhood
    exact eventually_atTop.mpr ⟨n,fun m later => smaller (shrinks later (visits m))⟩
  have compact := problem_5_4_9_a converges.isCompact_insert_range
  obtain ⟨_,⟨n,rfl⟩,avoids⟩ := refines _
    ((OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_closure,compact⟩).mem_nhds
      OnePoint.infty_notMem_image_coe)
  exact avoids (inside n (.inl (mem_image_of_mem _ (outside n))))
    (mem_image_of_mem _ (subset_closure (.inr (mem_range_self n))))
abbrev RegularFirstCountableHemicompactLocallyCompact := @p367_l21

theorem p355_l48 [T3Space X] [LindelofSpace X] (bounded : Pseudocompact X) :
    CompactSpace X := Chapter14.problem_14_4_3 bounded Chapter14.p338_l26
abbrev PseudocompactLindelofTThreeCompact := @p355_l48

theorem p355_l38 [Countable X] [T3Space X] (bounded : Pseudocompact X) : CompactSpace X :=
  p355_l48 bounded
abbrev CountablePseudocompactTThreeCompact := @p355_l38

theorem p355_l60 [SigmaCompactSpace X] [T3Space X] (bounded : Pseudocompact X) :
    CompactSpace X := p355_l48 bounded
abbrev SigmaCompactPseudocompactTThreeCompact := @p355_l60

theorem p355_l42 [LocallyCompactSpace X] [T2Space X] (bounded : Pseudocompact X)
    (hemi : Hemicompact X) : CompactSpace X := by
  haveI := problem_8_1_112_a hemi
  exact p355_l60 bounded
abbrev LocallyCompactHausdorffHemicompactPseudocompactIsCompact := @p355_l42

theorem p355_l44 [LocallyCompactSpace X] (closed : CompactSetsClosed X)
    (bounded : Pseudocompact X) (hemi : Hemicompact X) : CompactSpace X := by
  haveI := problem_8_1_7 closed
  exact p355_l42 bounded hemi
abbrev LocallyCompactKCHemicompactPseudocompactIsCompact := @p355_l44

theorem p355_l46 [FirstCountableTopology X] [T2Space X] (bounded : Pseudocompact X)
    (hemi : Hemicompact X) : CompactSpace X := by
  haveI := problem_8_1_129_local hemi example_5_4_4_a (.inl inferInstance)
  exact p355_l42 bounded hemi
abbrev FirstCountableHausdorffHemicompactPseudocompactIsCompact := @p355_l46

theorem p355_l62 [PseudoMetrizableSpace X] (bounded : Pseudocompact X) : CompactSpace X := by
  letI := pseudoMetrizableSpacePseudoMetric X
  exact Chapter14.problem_14_4_3 bounded Chapter14.p338_l24
abbrev PseudometrizablePseudocompactIsCompact := @p355_l62

theorem p372_l18 [NormalSpace X] (bounded : Pseudocompact X)
    {S : Set X} (closed : IsClosed S) : Pseudocompact S :=
  problem_8_6_112_b closed (problem_8_6_112_a bounded S)
abbrev ClosedSubspacesOfNormalPseudocompactSpaces := @p372_l18

private theorem glueBounds [Finite ι] (pieces : ι → Set X)
    (cover : ⋃ i, pieces i = univ) (bounded : ∀ i, Pseudocompact (pieces i)) : Pseudocompact X := by
  intro f
  let value (i : ι) : C(pieces i, ℝ) :=
    ⟨fun x => f x,(f.continuous.comp continuous_subtype_val)⟩
  have rangeEq : range f = ⋃ i, range (value i) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨i,member⟩ := mem_iUnion.mp (show x ∈ ⋃ i, pieces i by rw [cover]; trivial)
      exact mem_iUnion.mpr ⟨i,⟨x,member⟩,rfl⟩
    · intro member
      obtain ⟨i,x,rfl⟩ := mem_iUnion.mp member
      exact ⟨x.val,rfl⟩
  change BddAbove (range f) ∧ BddBelow (range f)
  rw [rangeEq]
  choose upper coversAbove using fun i => (bounded i (value i)).1
  choose lower coversBelow using fun i => (bounded i (value i)).2
  obtain ⟨ceiling,above⟩ := (finite_range upper).bddAbove
  obtain ⟨floor,below⟩ := (finite_range lower).bddBelow
  refine ⟨⟨ceiling,?_⟩,⟨floor,?_⟩⟩
  · intro y member
    obtain ⟨i,inside⟩ := mem_iUnion.mp member
    exact (coversAbove i inside).trans (above (mem_range_self i))
  · intro y member
    obtain ⟨i,inside⟩ := mem_iUnion.mp member
    exact (below (mem_range_self i)).trans (coversBelow i inside)

theorem p372_l48 [Finite ι] (pieces : ι → Set X) (_closed : ∀ i, IsClosed (pieces i))
    (cover : ⋃ i, pieces i = univ) (bounded : ∀ i, Pseudocompact (pieces i)) : Pseudocompact X :=
  glueBounds pieces cover bounded
abbrev PseudocompactnessFromFiniteClosedCover := @p372_l48

theorem p372_l50 [Finite ι] (pieces : ι → Set X) (_opened : ∀ i, IsOpen (pieces i))
    (cover : ⋃ i, pieces i = univ) (bounded : ∀ i, Pseudocompact (pieces i)) : Pseudocompact X :=
  glueBounds pieces cover bounded
abbrev PseudocompactnessFromFiniteOpenCover := @p372_l50

theorem p378_l21 (spaces : ι → Type*) [∀ i, TopologicalSpace (spaces i)]
    [Nonempty (∀ i, spaces i)] [PseudoMetrizableSpace (∀ i, spaces i)] (i : ι) :
    PseudoMetrizableSpace (spaces i) := by
  classical
  obtain ⟨base⟩ := ‹Nonempty (∀ i, spaces i)›
  exact (Chapter06.example_6_6_3 base i).isInducing.pseudoMetrizableSpace
abbrev PseudometrizableProductFactors := @p378_l21

theorem p380_l54 (spaces : ι → Type*) [∀ i, TopologicalSpace (spaces i)]
    [Nonempty (∀ i, spaces i)] [T0Space (∀ i, spaces i)] (i : ι) :
    T0Space (spaces i) := by
  classical
  obtain ⟨base⟩ := ‹Nonempty (∀ i, spaces i)›
  exact (Chapter06.example_6_6_3 base i).t0Space
abbrev KolmogorovProductFactors := @p380_l54

theorem p383_l14 [NormalSpace X] [T0Space X] [R0Space X] : T4Space X :=
  inferInstance
abbrev NormalSymmetricKolmogorovIsTFour := @p383_l14

end Wilansky.TopologyForAnalysis.Appendix
