import Wilansky.TopologyForAnalysis.Chapter08.Saturation
import Wilansky.TopologyForAnalysis.Chapter10.Infinity
import Mathlib.Topology.EMetricSpace.Paracompact

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter08 Chapter10

variable {X : Type*} [TopologicalSpace X]

private def neighbors (charts : X → Set X) (x : X) :=
  {y | (charts x ∩ charts y).Nonempty}

private theorem countableNeighbors {charts : X → Set X}
    (opened : ∀ x, IsOpen (charts x)) (finite : LocallyFinite charts)
    (x : X) [SecondCountableTopology (charts x)] : (neighbors charts x).Countable := by
  obtain ⟨sample,few,dense⟩ := exists_countable_dense (charts x)
  apply (few.biUnion fun p _ => (finite.point_finite p.val).countable).mono
  rintro y ⟨point,first,second⟩
  obtain ⟨p,inside,chosen⟩ := dense_iff_inter_open.mp dense _
    ((opened y).preimage continuous_subtype_val) ⟨⟨point,first⟩,second⟩
  exact mem_iUnion₂.mpr ⟨p,chosen,inside⟩

private def layer (charts : X → Set X) (start : X) : ℕ → Set X
  | 0 => {start}
  | n + 1 => ⋃ x ∈ layer charts start n, neighbors charts x

theorem countableChartSubcover [PreconnectedSpace X] (charts : X → Set X)
    (opened : ∀ x, IsOpen (charts x)) (cover : ⋃ x, charts x = univ)
    (fewNeighbors : ∀ x, {y | (charts x ∩ charts y).Nonempty}.Countable) :
    ∃ J : Set X, J.Countable ∧ ⋃ i : J, charts i = univ := by
  cases isEmpty_or_nonempty X with
  | inl empty => exact ⟨∅,countable_empty,eq_univ_of_forall fun x => isEmptyElim x⟩
  | inr inhabited =>
    obtain ⟨point⟩ := inhabited
    obtain ⟨start,member⟩ := iUnion_eq_univ_iff.mp cover point
    let reached := ⋃ n, layer charts start n
    have few : reached.Countable := by
      apply countable_iUnion
      intro n
      induction n with
      | zero => exact countable_singleton _
      | succ n previous => exact previous.biUnion fun x _ => fewNeighbors x
    let region := ⋃ i : reached, charts i
    have closed : IsClosed region := by
      apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro x outside
      obtain ⟨i,hit⟩ := iUnion_eq_univ_iff.mp cover x
      apply mem_of_superset ((opened i).mem_nhds hit)
      intro y insideY covered
      obtain ⟨j,memberY⟩ := mem_iUnion.mp covered
      obtain ⟨n,previous⟩ := mem_iUnion.mp j.property
      have next : i ∈ layer charts start (n + 1) :=
        mem_iUnion₂.mpr ⟨j.val,previous,y,memberY,insideY⟩
      exact outside (mem_iUnion.mpr ⟨⟨i,mem_iUnion.mpr ⟨n + 1,next⟩⟩,hit⟩)
    have hit : point ∈ region := mem_iUnion.mpr ⟨⟨start,mem_iUnion.mpr ⟨0,rfl⟩⟩,member⟩
    have full := (isClopen_iff.mp (show IsClopen region from
      ⟨closed,isOpen_iUnion fun i : reached => opened i⟩)).resolve_left
        (Set.nonempty_iff_ne_empty.mp ⟨point,hit⟩)
    exact ⟨reached,few,full⟩

theorem p379_l41 [PreconnectedSpace X] [MetrizableSpace X]
    (localBasis : ∀ x : X, ∃ U ∈ 𝓝 x, SecondCountableTopology U) : SeparableSpace X := by
  classical
  letI := metrizableSpaceMetric X
  choose U near small using localBasis
  obtain ⟨charts,opened,cover,finite,inside⟩ :=
    precise_refinement (fun x => interior (U x)) (fun _ => isOpen_interior)
      (eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (near x)⟩)
  haveI countableChart (x : X) : SecondCountableTopology (charts x) := by
    haveI := small x
    exact (IsEmbedding.inclusion ((inside x).trans interior_subset)).secondCountableTopology
  obtain ⟨J,few,full⟩ := countableChartSubcover charts opened cover
    (fun x => countableNeighbors opened finite x)
  letI : Countable J := few.to_subtype
  haveI : SecondCountableTopology X := secondCountableTopology_of_countable_cover
    (U := fun i : J => charts i) (fun i => opened i) full
  infer_instance
abbrev ConnectedMetrizableSpaceWithLocalCountableBasesIsSeparable := @p379_l41

theorem p379_l36 [PreconnectedSpace X] [MetrizableSpace X] [LocallyCompactSpace X] :
    SeparableSpace X := by
  letI := metrizableSpaceMetric X
  apply p379_l41
  intro x
  obtain ⟨K,compact,near⟩ := exists_compact_mem_nhds x
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  exact ⟨K,near,inferInstance⟩
abbrev ConnectedLocallyCompactMetrizableSpacesSeparable := @p379_l36

theorem p363_l15 [PreconnectedSpace X] [MetrizableSpace X] [LocallyCompactSpace X] :
    Hemicompact X := by
  letI := metrizableSpaceMetric X
  haveI := p379_l36 (X := X)
  exact problem_8_3_113_a
abbrev ConnectedLocallyCompactMetrizableSpacesHemicompact := @p363_l15

theorem p369_l77 [PreconnectedSpace X] [MetrizableSpace X] [LocallyCompactSpace X] :
    MetrizableSpace (OnePoint X) :=
  problem_10_1_112.mpr ⟨inferInstance,p379_l36,inferInstance⟩
abbrev OnePointExtensionOfConnectedLocallyCompactMetricSpace := @p369_l77

end Wilansky.TopologyForAnalysis.Appendix
