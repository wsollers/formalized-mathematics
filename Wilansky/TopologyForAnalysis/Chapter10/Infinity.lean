import Wilansky.TopologyForAnalysis.Chapter10.Separable
import Wilansky.TopologyForAnalysis.Chapter08.BoundaryExamples
import Wilansky.TopologyForAnalysis.Chapter08.Hemicompact
import Wilansky.TopologyForAnalysis.Chapter09.Homeomorphic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter10
open Set Topology Filter TopologicalSpace OnePoint Chapter05 Chapter08 Chapter09
variable {X : Type*} [t : TopologicalSpace X]

theorem problem_10_1_112_basis [SecondCountableTopology X] (hemi : Hemicompact X) :
    SecondCountableTopology (OnePoint X) := by
  obtain ⟨basis, small, _, generates⟩ := exists_countable_basis X
  obtain ⟨exhaustion, countable, valid, cofinal⟩ := hemi
  let original := ((↑) : X → OnePoint X)
  apply IsTopologicalBasis.secondCountableTopology _
    ((small.image (image original)).union (countable.image outside))
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ (⟨U, basic, rfl⟩ | ⟨K, chosen, rfl⟩)
    · exact isOpenEmbedding_coe.isOpenMap _ (generates.isOpen basic)
    · exact isOpen_compl_image_coe.mpr (valid chosen)
  intro point U hit opened
  induction point using OnePoint.rec with
  | infty =>
    obtain ⟨K, good, inside⟩ := hasBasis_nhds_infty.mem_iff.mp (opened.mem_nhds hit)
    obtain ⟨L, chosen, larger⟩ := cofinal K good
    rw [← compl_image_coe] at inside
    exact ⟨_, Or.inr (mem_image_of_mem _ chosen), infty_notMem_image_coe,
      (compl_subset_compl.mpr (image_mono larger)).trans inside⟩
  | coe x =>
    obtain ⟨V, basic, contains, within⟩ := generates.mem_nhds_iff.mp
      (continuous_coe.continuousAt (x := x) (opened.mem_nhds hit))
    exact ⟨_, Or.inl (mem_image_of_mem _ basic), mem_image_of_mem original contains,
      image_subset_iff.mpr within⟩
abbrev CountableBasisExtendedAtInfinity := @problem_10_1_112_basis

theorem problem_10_1_112 : MetrizableSpace (OnePoint X) ↔
    LocallyCompactSpace X ∧ SeparableSpace X ∧ MetrizableSpace X := by
  constructor
  · intro compatible
    haveI : SecondCountableTopology X := isOpenEmbedding_coe.isEmbedding.secondCountableTopology
    exact ⟨isOpenEmbedding_coe.locallyCompactSpace, inferInstance,
      isOpenEmbedding_coe.isEmbedding.metrizableSpace⟩
  · rintro ⟨localCompact, separable, compatible⟩
    haveI := (p207_l11 (X := X)).mpr ⟨separable,compatible⟩ |>.1
    haveI := problem_10_1_112_basis (X := X) problem_8_1_125
    exact p206_l42
abbrev OnePointMetrizationCriterion := @problem_10_1_112

private theorem pullCompact {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (e : X → Y) (bijective : Function.Bijective e) (continuous : Continuous e) :
    t ≤ induced e inferInstance ∧ @CompactSpace X (induced e inferInstance) := by
  refine ⟨continuous_iff_le_induced.mp continuous, ?_⟩
  letI := induced e (inferInstance : TopologicalSpace Y)
  exact (show IsClosedEmbedding e from ⟨bijective.1.isEmbedding_induced,
    by rw [bijective.2.range_eq]; exact isClosed_univ⟩).compactSpace

theorem problem_10_1_113_b [LocallyCompactSpace X] [T2Space X] :
    ∃ s : TopologicalSpace X, t ≤ s ∧ @CompactSpace X s ∧ @T2Space X s := by
  cases isEmpty_or_nonempty X with
  | inl empty => exact ⟨t, le_rfl, inferInstance, inferInstance⟩
  | inr inhabited =>
    obtain ⟨x⟩ := inhabited
    haveI : LocallyCompactSpace (↥({x}ᶜ : Set X)) :=
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal.locallyCompactSpace
    have bijective := (problem_8_1_121_puncture x).2
    have facts := pullCompact _ bijective (problem_8_1_121_corrected (fun _ h => h.isClosed) x)
    exact ⟨_,facts.1,facts.2,@IsEmbedding.t2Space X (NoPointExtension x)
      (induced (restore x) inferInstance) inferInstance inferInstance (restore x)
      bijective.1.isEmbedding_induced⟩
abbrev LocallyCompactHausdorffCoarserCompactHausdorff := @problem_10_1_113_b

theorem problem_10_1_113_a [LocallyCompactSpace X] [SeparableSpace X] [MetrizableSpace X] :
    ∃ s : TopologicalSpace X, t ≤ s ∧
      @CompactSpace X s ∧ @MetrizableSpace X s := by
  cases isEmpty_or_nonempty X with
  | inl empty => exact ⟨_, le_rfl, inferInstance, inferInstance⟩
  | inr inhabited =>
    obtain ⟨x⟩ := inhabited
    haveI := (p207_l11 (X := X)).mpr ⟨inferInstance,inferInstance⟩ |>.1
    haveI : LocallyCompactSpace (↥({x}ᶜ : Set X)) :=
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal.locallyCompactSpace
    haveI : MetrizableSpace (NoPointExtension x) :=
      problem_10_1_112.mpr ⟨inferInstance,inferInstance,inferInstance⟩
    have bijective := (problem_8_1_121_puncture x).2
    have facts := pullCompact _ bijective (problem_8_1_121_corrected (fun _ h => h.isClosed) x)
    exact ⟨_,facts.1,facts.2,@IsEmbedding.metrizableSpace X (NoPointExtension x)
      (induced (restore x) inferInstance) inferInstance inferInstance (restore x)
      bijective.1.isEmbedding_induced⟩
abbrev LocallyCompactSeparableMetricCoarserCompactMetric := @problem_10_1_113_a

theorem problem_10_1_113_c [LocallyCompactSpace X] [RegularSpace X] :
    ∃ s : TopologicalSpace X, t ≤ s ∧ @CompactSpace X s ∧ @RegularSpace X s := by
  letI : TopologicalSpace X := ⊤
  haveI : IndiscreteTopology X := ⟨rfl⟩
  exact ⟨⊤, le_top, inferInstance, inferInstance⟩
abbrev LocallyCompactRegularCoarserCompactRegular := @problem_10_1_113_c

theorem problem_10_1_114 (S : Set (ℝ × ℝ)) (vertical : ∀ x : ℝ, ∃! y, (x,y) ∈ S) :
    ∃ s : TopologicalSpace S, instTopologicalSpaceSubtype ≤ s ∧
      @CompactSpace S s ∧ @MetrizableSpace S s := by
  let project : S → ℝ := fun p => p.val.1
  have bijective : Function.Bijective project := by
    refine ⟨?_, fun x => ⟨⟨(x,(vertical x).choose), (vertical x).choose_spec.1⟩, rfl⟩⟩
    rintro ⟨⟨x,y⟩,left⟩ ⟨⟨z,w⟩,right⟩ (same : x = z)
    subst z
    exact Subtype.ext (Prod.ext rfl ((vertical x).unique left right))
  let source : TopologicalSpace S := inferInstance
  have regular : Continuous project := continuous_fst.comp continuous_subtype_val
  have fine := continuous_iff_le_induced.mp regular
  obtain ⟨s, weaker, compact, metric⟩ := problem_10_1_113_a (X := ℝ)
  have continuous : Continuous[source,s] project :=
    continuous_iff_le_induced.mpr (fine.trans (induced_mono weaker))
  have facts := @pullCompact S source ℝ s compact project bijective continuous
  refine ⟨induced project s,facts.1,facts.2,?_⟩
  letI := s
  exact @IsEmbedding.metrizableSpace S ℝ (induced project s) s metric project
    bijective.1.isEmbedding_induced
abbrev GraphAdmitsCoarserCompactMetricTopology := problem_10_1_114

-- `[NoncompactSpace X]` added because of Errata Wilansky-065.
theorem problem_10_1_203_corrected [NoncompactSpace X] [MetrizableSpace (OnePoint X)] :
    letI := metrizableSpaceMetric (OnePoint X)
    HCompletion ((↑) : X → OnePoint X) :=
  letI := metrizableSpaceMetric (OnePoint X)
  ⟨inferInstance,isOpenEmbedding_coe.isEmbedding,denseRange_coe⟩
abbrev NoncompactSourceOnePointHCompletion := @problem_10_1_203_corrected

theorem problem_10_1_203_counterexample : MetrizableSpace (OnePoint Unit) ∧
    ¬ DenseRange ((↑) : Unit → OnePoint Unit) := by
  refine ⟨problem_10_1_112.mpr ⟨inferInstance,inferInstance,inferInstance⟩, fun dense => ?_⟩
  obtain ⟨_,hit,x,rfl⟩ := mem_closure_iff.mp (dense ∞) _
    (theorem_8_1_1.2.2.1 (inferInstance : CompactSpace Unit)) rfl
  exact coe_ne_infty x hit
abbrev CompactSourceOnePointNotDense := problem_10_1_203_counterexample

theorem problem_10_1_203_minimum :
    MetrizableSpace (OnePoint ℝ) ∧ HCompletion (id : ℝ → ℝ) ∧
      ¬ Dominates (id : ℝ → ℝ) ((↑) : ℝ → OnePoint ℝ) := by
  refine ⟨problem_10_1_112.mpr ⟨inferInstance,inferInstance,inferInstance⟩,
    problem_9_2_204_identity.1, ?_⟩
  rintro ⟨map, onto, agree⟩
  obtain ⟨x, hit⟩ := onto ∞
  exact coe_ne_infty x ((congrFun agree x).symm.trans hit)
abbrev OnePointHCompletionNeedNotBeMinimum := problem_10_1_203_minimum

end Wilansky.TopologyForAnalysis.Chapter10
