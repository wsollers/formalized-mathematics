import Wilansky.TopologyForAnalysis.Appendix.LocalExamples
import Wilansky.TopologyForAnalysis.Chapter06.Quotients

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology Chapter05 Chapter06 Chapter08

variable {X : Type*} [TopologicalSpace X]

theorem p358_l45 [T35Space X] {U : Set (Beta X)} (opened : IsOpen U)
    (trace : IsPreconnected (U ∩ range eta)) : IsPreconnected U :=
  trace.subset_closure inter_subset_left (fun _ member =>
    opened.inter_closure ⟨member,etaDense _⟩)
abbrev ConnectedOriginalTraceControlsOpenBetaSet := @p358_l45

theorem p368_l12 [LocallyConnectedSpace X] {U : Set X} (opened : IsOpen U) :
    LocallyConnectedSpace U := opened.locallyConnectedSpace
abbrev OpenPartsOfLocallyConnectedSpaces := @p368_l12

theorem p368_l19 [LocallyConnectedSpace X] {S : Set X} {r : X → S}
    (retract : Chapter04.Retraction r) : LocallyConnectedSpace S :=
  problem_6_5_109_b (problem_6_5_11 retract)
abbrev LocalConnectednessOfRetracts := @p368_l19

theorem p368_l23_counterexample : IsOpen (univ : Set (OnePoint RationalCopy)) ∧
    IsPreconnected (univ : Set (OnePoint RationalCopy)) ∧
    ¬ LocallyConnectedSpace (OnePoint RationalCopy) :=
  ⟨isOpen_univ,preconnectedSpace_iff_univ.mp problem_8_1_127_rationals.1,p368_l42⟩
abbrev OneOpenConnectedPieceDoesNotEnsureLocalConnectedness := p368_l23_counterexample
-- The pieces are locally connected, not only connected: added because of Errata Wilansky-100.
theorem p368_l23_corrected {X ι : Type*} [TopologicalSpace X] (U : ι → Set X)
    (opened : ∀ i, IsOpen (U i)) (covers : ⋃ i, U i = univ)
    (pieces : ∀ i, LocallyConnectedSpace (U i)) : LocallyConnectedSpace X := by
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr fun x V near => ?_
  obtain ⟨i,inside⟩ := mem_iUnion.mp (covers.symm ▸ mem_univ x : x ∈ ⋃ i, U i)
  obtain ⟨W,smaller,wide,member,joined⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp (pieces i) ⟨x,inside⟩
      (Subtype.val ⁻¹' V) (continuous_subtype_val.continuousAt.preimage_mem_nhds near)
  exact ⟨Subtype.val '' W,image_subset_iff.mpr smaller,
    (opened i).isOpenMap_subtype_val _ wide,⟨⟨x,inside⟩,member,rfl⟩,
    joined.image _ continuous_subtype_val.continuousOn⟩
abbrev OpenLocallyConnectedPiecesEnsureLocalConnectedness := @p368_l23_corrected

private theorem locallyConnectedProduct {ι : Type*} (factors : ι → Type*)
    [∀ i, TopologicalSpace (factors i)] [∀ i, LocallyConnectedSpace (factors i)]
    (exceptional : {i | ¬ PreconnectedSpace (factors i)}.Finite) :
    LocallyConnectedSpace (∀ i, factors i) := by
  classical
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro point U near
  obtain ⟨_,⟨sides,opened,finite,rfl⟩,member,inside⟩ :=
    (theorem_6_4_3 factors).mem_nhds_iff.mp near
  let support := {i | sides i ≠ univ} ∪ {i | ¬ PreconnectedSpace (factors i)}
  have refineSide (i : ι) : ∃ V : Set (factors i), V ⊆ sides i ∧ IsOpen V ∧
      point i ∈ V ∧ IsPreconnected V ∧ (i ∉ support → V = univ) := by
    by_cases active : i ∈ support
    · obtain ⟨V,bound,openV,hit,connected⟩ :=
        locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
          (inferInstance : LocallyConnectedSpace (factors i)) (point i) (sides i)
          ((opened i).1.mem_nhds (member i trivial))
      exact ⟨V,bound,openV,hit,connected.2,fun absent => (absent active).elim⟩
    · have whole : sides i = univ := Classical.byContradiction fun proper => active (.inl proper)
      have connected : PreconnectedSpace (factors i) :=
        Classical.byContradiction fun disconnected => active (.inr disconnected)
      exact ⟨univ,whole.ge,isOpen_univ,trivial,preconnectedSpace_iff_univ.mp connected,fun _ => rfl⟩
  choose V bound openV hit connected unchanged using refineSide
  have boxOpen : IsOpen (univ.pi V) := by
    apply (theorem_6_4_3 factors).isOpen
    refine ⟨V,fun i => ⟨openV i,_,hit i⟩,(finite.union exceptional).subset ?_,rfl⟩
    exact fun i changed => Classical.byContradiction fun absent => changed (unchanged i absent)
  have contains : point ∈ univ.pi V := fun i _ => hit i
  have smaller : univ.pi V ⊆ univ.pi sides := fun _ pointInBox i hi => bound i (pointInBox i hi)
  exact ⟨univ.pi V,smaller.trans inside,boxOpen,contains,
    ⟨⟨point,contains⟩,isPreconnected_univ_pi connected⟩⟩

theorem p368_l13 {ι : Type*} [Finite ι] (factors : ι → Type*)
    [∀ i, TopologicalSpace (factors i)] [∀ i, LocallyConnectedSpace (factors i)] :
    LocallyConnectedSpace (∀ i, factors i) := locallyConnectedProduct factors (Set.toFinite _)
abbrev FiniteProductsOfLocallyConnectedSpaces := @p368_l13

theorem p368_l17 {ι : Type*} (factors : ι → Type*) [∀ i, TopologicalSpace (factors i)]
    [∀ i, LocallyConnectedSpace (factors i)] [∀ i, PreconnectedSpace (factors i)] :
    LocallyConnectedSpace (∀ i, factors i) := by
  apply locallyConnectedProduct
  exact (finite_empty : (∅ : Set ι).Finite).subset fun i failure => (failure inferInstance).elim
abbrev ProductsOfConnectedLocallyConnectedSpaces := @p368_l17

end Wilansky.TopologyForAnalysis.Appendix
