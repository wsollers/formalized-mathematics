import Wilansky.TopologyForAnalysis.Chapter08.CountableUnions
import Wilansky.TopologyForAnalysis.Chapter05.Countability
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.UniformSpace.Completion
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter05 Chapter08
variable {X Y ι : Type*} [original : TopologicalSpace X] [TopologicalSpace Y] {S : Set X}

theorem p353_l26 (spaces : ι → Type*) [∀ i, TopologicalSpace (spaces i)]
    [Nonempty (∀ i, spaces i)] [BaireSpace (∀ i, spaces i)] (i : ι) :
    BaireSpace (spaces i) := by
  classical
  obtain ⟨base⟩ := ‹Nonempty (∀ i, spaces i)›
  have projection : IsOpenQuotientMap (Function.eval i : (∀ j, spaces j) → spaces i) :=
    ⟨fun value => ⟨Function.update base i value,Function.update_self i value base⟩,
      continuous_apply i,isOpenMap_eval i⟩
  exact projection.baireSpace
abbrev NonemptyBaireProductFactors := @p353_l26

theorem p353_l30 [CompactSpace X] [T2Space X] (nice : IsGδ S) : BaireSpace S :=
  nice.baireSpace_of_t2Space_locallyCompactSpace
abbrev CompactHausdorffGDeltaBaire := @p353_l30

theorem p359_l61 [Finite ι] (pieces : ι → Set X) (_closed : ∀ i, IsClosed (pieces i))
    (cover : ⋃ i, pieces i = univ) [∀ i, CountablyCompactSpace (pieces i)] :
    CountablyCompactSpace X := by
  apply isCountablyCompact_univ_iff.mp
  rw [← cover]
  exact isCountablyCompact_iUnion fun _ =>
    isCountablyCompact_iff_countablyCompactSpace.mpr inferInstance
abbrev CountableCompactnessFromFiniteClosedCover := @p359_l61

theorem p362_l12 [FirstCountableTopology X] {f : X → Y} (regular : Continuous f)
    (opened : IsOpenMap f) (onto : Function.Surjective f) : FirstCountableTopology Y := by
  constructor
  intro y
  obtain ⟨x,rfl⟩ := onto y
  rw [← opened.map_nhds_eq (regular.continuousAt (x := x))]
  infer_instance
abbrev OpenContinuousImagesFirstCountable := @p362_l12

theorem p362_l28 [Countable ι] (spaces : ι → Type*) [∀ i, TopologicalSpace (spaces i)]
    [∀ i, FirstCountableTopology (spaces i)] : FirstCountableTopology (∀ i, spaces i) :=
  inferInstance
abbrev CountableProductsFirstCountable := @p362_l28

theorem p362_l37 [Finite ι] (pieces : ι → Set X) (opened : ∀ i, IsOpen (pieces i))
    (cover : ⋃ i, pieces i = univ) [∀ i, FirstCountableTopology (pieces i)] :
    FirstCountableTopology X := by
  constructor
  intro x
  obtain ⟨i,inside⟩ := mem_iUnion.mp (show x ∈ ⋃ i, pieces i by rw [cover]; trivial)
  let point : pieces i := ⟨x,inside⟩
  have equality : Filter.map Subtype.val (𝓝 point) = 𝓝 x :=
    (opened i).isOpenMap_subtype_val.map_nhds_eq continuous_subtype_val.continuousAt
  rw [← equality]
  infer_instance
abbrev FirstCountabilityFromFiniteOpenCover := @p362_l37

theorem p362_l39 [FirstCountableTopology X] (S : Set X) : FirstCountableTopology S :=
  inferInstance
abbrev SubspaceFirstCountability := @p362_l39

theorem p364_l07 [Countable X] (S : Set X) : SeparableSpace S := inferInstance
abbrev CountableSpacesHereditarilySeparable := @p364_l07

theorem p366_l23 [LindelofSpace X] (pieces : FSigmaSet S) : LindelofSpace S := by
  obtain ⟨family,small,closed,rfl⟩ := pieces
  exact isLindelof_iff_lindelofSpace.mp
    (small.isLindelof_sUnion fun F member => (closed F member).isLindelof)
abbrev CountableClosedUnionInLindelof := @p366_l23

theorem p366_l74 [Finite ι] (pieces : ι → Set X) (_opened : ∀ i, IsOpen (pieces i))
    (cover : ⋃ i, pieces i = univ) [∀ i, LindelofSpace (pieces i)] : LindelofSpace X := by
  apply isLindelof_univ_iff.mp
  rw [← cover]
  exact isLindelof_iUnion fun _ => isLindelof_iff_lindelofSpace.mpr inferInstance
abbrev FiniteOpenLindelofCover := @p366_l74

theorem p376_l07 [Countable X] : SigmaCompactSpace X := by
  obtain ⟨family,small,finite,cover⟩ :=
    (example_8_1_4_finite (univ : Set X)).mpr (Set.to_countable _)
  exact SigmaCompactSpace.of_countable _ small (fun K member => (finite K member).isCompact) cover
abbrev CountableSpacesSigmaCompact := @p376_l07

theorem p376_l10 [SigmaCompactSpace X] {f : X → Y} (regular : Continuous f)
    (onto : Function.Surjective f) : SigmaCompactSpace Y := by
  have small := isSigmaCompact_range regular
  rw [onto.range_eq] at small
  exact isSigmaCompact_univ_iff.mp small
abbrev SurjectiveContinuousImagesSigmaCompact := @p376_l10

theorem p376_l18 [SigmaCompactSpace X] (closed : IsClosed S) : SigmaCompactSpace S :=
  closed.sigmaCompactSpace
abbrev ClosedSubspacesSigmaCompact := @p376_l18

theorem p376_l21 [SigmaCompactSpace X] (pieces : FSigmaSet S) : SigmaCompactSpace S := by
  obtain ⟨family,small,closed,rfl⟩ := pieces
  exact isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_sUnion family small fun F =>
    isSigmaCompact_iff_sigmaCompactSpace.mpr (closed F F.property).sigmaCompactSpace)
abbrev CountableClosedUnionInSigmaCompact := @p376_l21

theorem p376_l24 (spaces : ι → Type*) [∀ i, TopologicalSpace (spaces i)]
    [Nonempty (∀ i, spaces i)] [SigmaCompactSpace (∀ i, spaces i)] (i : ι) :
    SigmaCompactSpace (spaces i) := by
  classical
  obtain ⟨base⟩ := ‹Nonempty (∀ i, spaces i)›
  apply p376_l10 (continuous_apply i)
  exact fun value => ⟨Function.update base i value,Function.update_self i value base⟩
abbrev NonemptySigmaCompactProductFactors := @p376_l24

theorem p376_l33 [CompactSpace X] : SigmaCompactSpace X := inferInstance
abbrev CompactSpacesSigmaCompact := @p376_l33

theorem p376_l47 [Finite ι] (spaces : ι → Type*) [∀ i, TopologicalSpace (spaces i)]
    [∀ i, SigmaCompactSpace (spaces i)] : SigmaCompactSpace (∀ i, spaces i) :=
  inferInstance
abbrev FiniteProductsSigmaCompact := @p376_l47

theorem p376_l52 [compactCover : SigmaCompactSpace X] {coarse : TopologicalSpace X}
    (weaker : original ≤ coarse) : @SigmaCompactSpace X coarse :=
  @p376_l10 X X original coarse compactCover id (continuous_id_of_le weaker) Function.surjective_id
abbrev CoarseningPreservesSigmaCompactness := @p376_l52

theorem p376_l56 [Finite ι] (pieces : ι → Set X) (_opened : ∀ i, IsOpen (pieces i))
    (cover : ⋃ i, pieces i = univ) [∀ i, SigmaCompactSpace (pieces i)] :
    SigmaCompactSpace X := by
  apply isSigmaCompact_univ_iff.mp
  rw [← cover]
  exact isSigmaCompact_iUnion pieces fun _ => isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
abbrev FiniteOpenSigmaCompactCover := @p376_l56

theorem p376_l71_a (n : ℕ) : SigmaCompactSpace (Fin n → ℝ) := inferInstance
abbrev RealFinitePowersSigmaCompact := p376_l71_a

theorem p377_l13 [SecondCountableTopology X] {f : X → Y} (regular : Continuous f)
    (opened : IsOpenMap f) (onto : Function.Surjective f) : SecondCountableTopology Y :=
  (opened.isQuotientMap regular onto).secondCountableTopology opened
abbrev OpenContinuousImagesSecondCountable := @p377_l13

theorem p377_l26 [Countable ι] (spaces : ι → Type*) [∀ i, TopologicalSpace (spaces i)]
    [∀ i, SecondCountableTopology (spaces i)] : SecondCountableTopology (∀ i, spaces i) :=
  inferInstance
abbrev CountableProductsSecondCountable := @p377_l26

theorem p377_l37 [Countable ι] (family : ι → TopologicalSpace X)
    (small : ∀ i, @SecondCountableTopology X (family i)) :
    @SecondCountableTopology X (⨅ i, family i) :=
  secondCountableTopology_iInf small
abbrev CountablyGeneratedJoinSecondCountable := @p377_l37

theorem p377_l39 [Finite ι] (pieces : ι → Set X) (opened : ∀ i, IsOpen (pieces i))
    (cover : ⋃ i, pieces i = univ) [∀ i, SecondCountableTopology (pieces i)] :
    SecondCountableTopology X := secondCountableTopology_of_countable_cover opened cover
abbrev FiniteOpenSecondCountableCover := @p377_l39

theorem p379_l31 [SeparableSpace X] (opened : IsOpen S) : SeparableSpace S :=
  opened.isOpenEmbedding_subtypeVal.separableSpace
abbrev OpenSubspacesSeparable := @p379_l31

theorem p379_l33 (M : Type*) [MetricSpace M] [SeparableSpace M] :
    SeparableSpace (UniformSpace.Completion M) := inferInstance
abbrev SeparableMetricCompletion := p379_l33

theorem p379_l59 {first second : TopologicalSpace X}
    (metricFirst : @MetrizableSpace X first) (metricSecond : @MetrizableSpace X second)
    (smallFirst : @SeparableSpace X first) (smallSecond : @SeparableSpace X second) :
    @SeparableSpace X (first ⊓ second) := by
  have left : @SecondCountableTopology X first := by
    letI := first
    letI := metrizableSpaceMetric X
    exact UniformSpace.secondCountable_of_separable X
  have right : @SecondCountableTopology X second := by
    letI := second
    letI := metrizableSpaceMetric X
    exact UniformSpace.secondCountable_of_separable X
  let family : Bool → TopologicalSpace X := fun side => if side then first else second
  have bases : ∀ side, @SecondCountableTopology X (family side) := by
    intro side
    cases side
    · exact right
    · exact left
  have joint := secondCountableTopology_iInf (t := family) bases
  rw [iInf_bool_eq] at joint
  exact @SecondCountableTopology.to_separableSpace X (first ⊓ second) joint
abbrev SeparableJoinOfTwoMetrizableTopologies := @p379_l59

theorem p380_l10 [CountablyCompactSpace X] [FrechetUrysohnSpace X] : SeqCompactSpace X :=
  inferInstance
abbrev CountablyCompactFrechetSequentiallyCompact := @p380_l10

theorem p380_l19 [CountablyCompactSpace X] [SequentialSpace X] [T2Space X] :
    SeqCompactSpace X := inferInstance
abbrev CountablyCompactSequentialHausdorffIsSequentiallyCompact := @p380_l19

theorem p384_l22 {U : Type*} [UniformSpace U] {A B : Set U}
    (bounded : TotallyBounded B) (inside : A ⊆ B) : TotallyBounded A :=
  bounded.subset inside
abbrev TotalBoundednessPassesToSubsets := @p384_l22

end Wilansky.TopologyForAnalysis.Appendix
