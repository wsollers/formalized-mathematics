import Wilansky.TopologyForAnalysis.Appendix.Images
import Wilansky.TopologyForAnalysis.Chapter05.CompactMaps
import Wilansky.TopologyForAnalysis.Chapter06.SimpleExtensions
import Mathlib.Topology.Compactification.OnePoint.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter06
variable {X : Type*} [original : TopologicalSpace X] {S : Set X}

private theorem extensionCluster (family : Filter X)
    (ambient : ∃ x ∈ (univ : Set X), ClusterPt x family)
    (outside : (family ⊓ 𝓟 Sᶜ).NeBot → ∃ x ∈ Sᶜ, ClusterPt x (family ⊓ 𝓟 Sᶜ)) :
    ∃ x ∈ (univ : Set X), @ClusterPt X (SimpleExtension original S) x family := by
  by_cases supported : S ∈ family
  · obtain ⟨x,_,cluster⟩ := ambient
    refine ⟨x,trivial,?_⟩
    unfold ClusterPt
    by_cases inside : x ∈ S
    · rw [p111_l31 inside,inf_assoc,inf_eq_right.mpr (le_principal_iff.mpr supported)]
      exact cluster
    · rw [p111_l37 inside]
      exact cluster
  · obtain ⟨x,miss,cluster⟩ := outside (notMem_iff_inf_principal_compl.mp supported)
    refine ⟨x,trivial,?_⟩
    unfold ClusterPt
    rw [p111_l37 (show x ∉ S from miss)]
    exact cluster.mono inf_le_left

theorem p355_l73 [CompactSpace X] (small : IsCompact Sᶜ) :
    @CompactSpace X (SimpleExtension original S) := by
  apply (@isCompact_univ_iff X (SimpleExtension original S)).mp
  intro family nonempty supported
  exact extensionCluster family (isCompact_univ supported) fun nonemptyPart => small inf_le_right
abbrev CompactSimpleExtensionFromCompactComplement := @p355_l73

theorem p359_l51 [CountablyCompactSpace X] (small : IsCountablyCompact Sᶜ) :
    @CountablyCompactSpace X (SimpleExtension original S) := by
  apply (@isCountablyCompact_univ_iff X (SimpleExtension original S)).mp
  intro family nonempty countable supported
  exact extensionCluster family (CountablyCompactSpace.isCountablyCompact_univ supported)
    fun nonemptyPart => small inf_le_right
abbrev CountablyCompactSimpleExtensionFromCountablyCompactComplement := @p359_l51

theorem p366_l56 [LindelofSpace X] (small : IsLindelof Sᶜ) :
    @LindelofSpace X (SimpleExtension original S) := by
  apply (@isLindelof_univ_iff X (SimpleExtension original S)).mp
  intro family nonempty intersections supported
  exact extensionCluster family (isLindelof_univ supported)
    fun nonemptyPart => small inf_le_right
abbrev LindelofSimpleExtensionFromLindelofComplement := @p366_l56

theorem p379_l48 (S : Set X) [SeparableSpace X] [SeparableSpace S] :
    @SeparableSpace X (SimpleExtension original S) := by
  obtain ⟨ambient,small,dense⟩ := exists_countable_dense X
  obtain ⟨part,few,relative⟩ := exists_countable_dense S
  refine @SeparableSpace.mk X (SimpleExtension original S)
    ⟨ambient ∪ Subtype.val '' part,small.union (few.image _),fun x => ?_⟩
  apply (@mem_closure_iff_nhds X (SimpleExtension original S) x _).mpr
  intro U near
  by_cases member : x ∈ S
  · rw [p111_l31 member,mem_inf_principal] at near
    obtain ⟨y,hit,chosen⟩ := mem_closure_iff_nhds.mp (relative ⟨x,member⟩) _
      (continuous_subtype_val.continuousAt (x := (⟨x,member⟩ : S)) near)
    exact ⟨y.val,hit y.property,.inr (mem_image_of_mem _ chosen)⟩
  · rw [p111_l37 member] at near
    obtain ⟨y,hit,chosen⟩ := mem_closure_iff_nhds.mp (dense x) _ near
    exact ⟨y,hit,.inl chosen⟩
abbrev AdjoiningASeparableOpenSetPreservesSeparability := @p379_l48

theorem extensionTrace (S : Set X) :
    induced (Subtype.val : S → X) (SimpleExtension original S) = induced Subtype.val original := by
  simp [SimpleExtension,example_6_2_2,induced_inf,induced_generateFrom_eq,
    show (Subtype.val : S → X) ⁻¹' S = univ from by ext; simp]
  exact le_generateFrom fun _ member => (mem_singleton_iff.mp member).symm ▸ isOpen_univ

theorem p380_l29 [SeqCompactSpace X] (_closed : IsClosed S) (small : IsSeqCompact Sᶜ) :
    @SeqCompactSpace X (SimpleExtension original S) := by
  apply (@isSeqCompact_univ_iff X (SimpleExtension original S)).mp
  intro terms _
  by_cases visits : ∃ᶠ n in atTop, terms n ∈ Sᶜ
  · obtain ⟨x,outside,indices,increasing,limit⟩ := small.subseq_of_frequently_in visits
    refine ⟨x,trivial,indices,increasing,?_⟩
    rwa [p111_l37 (show x ∉ S from outside)]
  · have inside : ∀ᶠ n in atTop, terms n ∈ S := by
      simpa only [not_frequently,mem_compl_iff,not_not] using visits
    obtain ⟨x,indices,increasing,limit⟩ := SeqCompactSpace.tendsto_subseq terms
    refine ⟨x,trivial,indices,increasing,?_⟩
    by_cases member : x ∈ S
    · rw [p111_l31 member]
      exact tendsto_inf.mpr ⟨limit,tendsto_principal.mpr (increasing.tendsto_atTop.eventually inside)⟩
    · rwa [p111_l37 member]
abbrev SequentialCompactnessAfterAdjoiningClosedSet := @p380_l29

theorem p358_l41 (dense : Dense S) (connected : IsPreconnected S) :
    @PreconnectedSpace X (SimpleExtension original S) := by
  have retained : @Dense X (SimpleExtension original S) S := by
    intro x
    by_cases member : x ∈ S
    · exact (@subset_closure X (SimpleExtension original S) S) member
    · rw [@mem_closure_iff_frequently X (SimpleExtension original S) x S,p111_l37 member]
      exact mem_closure_iff_frequently.mp (dense x)
  have stillConnected : @IsPreconnected X (SimpleExtension original S) S := by
    rw [@isPreconnected_iff_preconnectedSpace X (SimpleExtension original S) S]
    change @PreconnectedSpace S (induced Subtype.val (SimpleExtension original S))
    rw [extensionTrace]
    exact isPreconnected_iff_preconnectedSpace.mp connected
  letI := SimpleExtension original S
  have connectedClosure := stillConnected.closure
  rw [retained.closure_eq] at connectedClosure
  exact preconnectedSpace_iff_univ.mpr connectedClosure
abbrev DenseConnectedNewOpenKeepsSpaceConnected := @p358_l41

theorem p355_l105 : CompactSpace (OnePoint ℕ) ∧
    ¬ @CompactSpace (OnePoint ℕ) (SimpleExtension inferInstance {OnePoint.infty}) := by
  refine ⟨inferInstance,fun compact => ?_⟩
  have opened : IsOpen ({OnePoint.infty} : Set (OnePoint ℕ)) :=
    p111_l23.mp (Chapter05.p104_l14 inf_le_left compact inferInstance)
  have dense : Dense (range ((↑) : ℕ → OnePoint ℕ)) := OnePoint.denseRange_coe
  obtain ⟨_,hit,⟨n,rfl⟩⟩ := dense_iff_inter_open.mp dense _ opened (singleton_nonempty _)
  exact OnePoint.coe_ne_infty n hit
abbrev OpeningTheLimitOfACompactSequenceDestroysCompactness := p355_l105

theorem p375_l67_counterexample :
    Dense (univ : Set ℝ) ∧ @RegularSpace ℝ (SimpleExtension inferInstance univ) := by
  rw [p111_l23.mpr isOpen_univ]
  exact ⟨dense_univ,inferInstance⟩
abbrev AdjoiningAnAlreadyOpenDenseSetCanPreserveRegularity := p375_l67_counterexample

end Wilansky.TopologyForAnalysis.Appendix
