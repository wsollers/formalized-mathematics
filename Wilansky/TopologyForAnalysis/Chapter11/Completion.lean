import Wilansky.TopologyForAnalysis.Chapter11.Gauges
import Wilansky.TopologyForAnalysis.Chapter09.Homeomorphic
import Wilansky.TopologyForAnalysis.Chapter09.SequenceModel
import Mathlib.Topology.UniformSpace.Completion

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace TopologicalSpace
open scoped Uniformity
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

section
variable [UniformSpace X] [UniformSpace Y] [UniformSpace Z]

def p251_l41 (e : X → Y) := CompleteSpace Y ∧ IsUniformEmbedding e ∧ DenseRange e
abbrev UniformCompletion := @p251_l41 -- 251:40-44
def p251_l46 (e : X → Y) := UniformCompletion e ∧ T0Space Y
abbrev SeparatedCompletion := @p251_l46 -- 251:46-47
theorem theorem_11_5_4 : UniformCompletion (CauchyFilter.pureCauchy : X → CauchyFilter X) :=
  ⟨inferInstance,CauchyFilter.isUniformEmbedding_pureCauchy,CauchyFilter.denseRange_pureCauchy⟩
abbrev UniformCompletionExists := @theorem_11_5_4 -- 251:54-252:7 CauchyFilter.isUniformEmbedding_pureCauchy CauchyFilter.denseRange_pureCauchy

theorem p251_l48 {e : X → Y} (completion : UniformCompletion e) [CompleteSpace Z]
    {f : X → Z} (uniform : UniformContinuous f) :
    ∃ F : Y → Z, UniformContinuous F ∧ F ∘ e = f := by
  let onto := UniformEquiv.ofIsUniformEmbedding e completion.2.1
  obtain ⟨F,regular,agrees⟩ := theorem_11_3_4 (show Dense (range e) from completion.2.2)
    (uniform.comp onto.uniformContinuous_symm)
  refine ⟨F,regular,funext fun x => ?_⟩
  exact (agrees (onto x)).trans (congrArg f (onto.symm_apply_apply x))
abbrev UniformCompletionExtension := @p251_l48 -- 251:48-53 UniformEquiv.ofIsUniformEmbedding
abbrev definition_11_5_1 (X : Type*) [UniformSpace X] [T0Space X] := Completion X
abbrev Gamma := definition_11_5_1 -- 253:33-37 =UniformSpace.Completion
theorem theorem_11_5_6_a [T0Space X] : SeparatedCompletion ((↑) : X → Completion X) :=
  ⟨⟨inferInstance,Completion.isUniformEmbedding_coe X,Completion.denseRange_coe⟩,inferInstance⟩
abbrev SeparatedCompletionExists := @theorem_11_5_6_a -- 253:19-20 UniformSpace.Completion.isUniformEmbedding_coe
def completionPackage {e : X → Y} (completion : SeparatedCompletion e) : AbstractCompletion X :=
  ⟨Y,e,inferInstance,completion.1.1,completion.2,completion.1.2.1.toIsUniformInducing,completion.1.2.2⟩
theorem theorem_11_5_6_b {e : X → Y} {f : X → Z}
    (left : SeparatedCompletion e) (right : SeparatedCompletion f) :
    ∃ h : Y ≃ᵤ Z, h ∘ e = f :=
  ⟨(completionPackage left).compareEquiv (completionPackage right),
    funext ((completionPackage left).compare_coe (completionPackage right))⟩
abbrev SeparatedCompletionsAgreeOverSource := @theorem_11_5_6_b -- 253:21-32 AbstractCompletion.compareEquiv

theorem corollary_11_5_1 [T0Space Y] {D : Set X} (dense : Dense D) {f : X → Y}
    (regular : Continuous f) (uniform : UniformContinuous fun x : D => f x) :
    UniformContinuous f := problem_11_3_10 dense regular uniform
abbrev SeparatedDenseUniformTest := @corollary_11_5_1 -- 254:8-16
theorem problem_11_5_203_a {D : Set X} (dense : Dense D) {f : X → Y}
    (regular : Continuous f) (uniform : UniformContinuous fun x : D => f x) :
    UniformContinuous f := problem_11_3_10 dense regular uniform
abbrev DenseUniformTestWithoutSeparation := @problem_11_5_203_a -- 256:12
theorem problem_11_5_1 {e : X → Y} (completion : UniformCompletion e) :
    CompactSpace Y ↔ TotallyBounded (univ : Set X) := by
  have embedded := completion.2.1.toIsUniformInducing
  rw [theorem_11_3_7,and_iff_left completion.1,← totallyBounded_image_iff embedded,
    image_univ,← totallyBounded_closure (s := range e),completion.2.2.closure_range]
abbrev CompactUniformCompletionCriterion := @problem_11_5_1 -- 254:32-35 totallyBounded_image_iff
abbrev p254_l35 (X : Type*) [UniformSpace X] := TotallyBounded (univ : Set X)
abbrev PrecompactUniformSpace := p254_l35 -- 254:34-35 =TotallyBounded
def p254_l36 (X : Type*) [UniformSpace X] [T0Space X] := Chapter08.Realcompact (Gamma X)
abbrev PreRealcompact := p254_l36 -- 254:35-36

def problem_11_5_110_def (X : Type*) [UniformSpace X] :=
  ∀ S : Set X, IsClosed S → TotallyBounded S → IsCompact S
abbrev NeumannComplete := problem_11_5_110_def -- 255:45-46
theorem problem_11_5_110_a [CompleteSpace X] : NeumannComplete X :=
  fun _ closed bounded => bounded.isCompact_of_isClosed closed
abbrev CompleteImpliesNeumannComplete := @problem_11_5_110_a -- 255:46-47 TotallyBounded.isCompact_of_isClosed
theorem problem_11_5_110_b (complete : NeumannComplete X) : SequentialCompleteness X := by
  intro x small
  have compact := complete _ isClosed_closure small.totallyBounded_range.closure
  obtain ⟨limit,_,cluster⟩ := compact (f := map x atTop) (le_principal_iff.mpr
    (mem_of_superset (range_mem_map : range x ∈ map x atTop) subset_closure))
  exact ⟨limit,le_nhds_of_cauchy_adhp small cluster⟩
abbrev NeumannCompleteImpliesSequentiallyComplete := @problem_11_5_110_b -- 255:47-49 CauchySeq.totallyBounded_range
theorem problem_11_5_110_hint {x : ℕ → X} (small : CauchySeq x) : TotallyBounded (range x) :=
  small.totallyBounded_range
abbrev CauchySequencePrecompactRange := @problem_11_5_110_hint -- 255:48-49 =CauchySeq.totallyBounded_range
end

theorem problem_11_5_110_c [PseudoMetricSpace X] :
    (NeumannComplete X ↔ CompleteSpace X) ∧ (CompleteSpace X ↔ SequentialCompleteness X) :=
  ⟨⟨fun complete => problem_11_3_1_b.mpr (problem_11_5_110_b complete),
    fun _ => problem_11_5_110_a⟩,problem_11_3_1_b⟩
abbrev ThreeSemimetricCompletenessesCoincide := @problem_11_5_110_c -- 255:50-51
theorem p251_l45 [PseudoMetricSpace X] [PseudoMetricSpace Y] {e : X → Y}
    (completion : Chapter09.Completes e) : UniformCompletion e := by
  have preserves : Isometry e := completion.2.1.2
  exact ⟨completion.1,⟨preserves.isUniformInducing,completion.2.1.1⟩,completion.2.2⟩
abbrev IsometricCompletionIsUniform := @p251_l45 -- 251:44-46 Isometry.isUniformInducing

theorem p252_l03 [UniformSpace X] :
    let coordinates := fun (x : X) (d : Gauge (inferInstance : UniformSpace X)) =>
      Chapter09.ConstantWord (gaugeDiagonal x d)
    UniformCompletion (inclusion (subset_closure : range coordinates ⊆ closure (range coordinates)) ∘
      rangeFactorization coordinates) := by
  intro coordinates
  let gauges := Gauge (inferInstance : UniformSpace X)
  have each (d : gauges) :
      UniformCompletion (Chapter09.ConstantWord : GaugeCopy d → Chapter09.CauchyWords (GaugeCopy d)) :=
    p251_l45 (Chapter09.theorem_9_2_2 (GaugeCopy d))
  haveI : ∀ d : gauges, CompleteSpace (Chapter09.CauchyWords (GaugeCopy d)) :=
    fun d => (each d).1
  have embedding : IsUniformEmbedding coordinates := by
    constructor
    · apply isUniformInducing_iff_uniformSpace.mpr
      refine Eq.trans ?_ (theorem_11_5_3 (X := X)).toIsUniformInducing.comap_uniformSpace
      simp only [Pi.uniformSpace_eq,UniformSpace.comap_iInf,← UniformSpace.comap_comap]
      apply iInf_congr
      intro d
      change UniformSpace.comap (Chapter09.ConstantWord ∘ (fun x : X => gaugeDiagonal x d)) _ = _
      rw [UniformSpace.comap_comap,(each d).2.1.toIsUniformInducing.comap_uniformSpace]
      rfl
    · intro x y equal
      apply theorem_11_5_3.injective
      exact funext fun d => (each d).2.1.injective (congrFun equal d)
  refine ⟨problem_11_3_8_a isClosed_closure,?_,?_⟩
  · exact isUniformEmbedding_subtype_val.of_comp_iff.mp embedding
  · exact ((denseRange_inclusion_iff subset_closure).mpr Subset.rfl).comp
      rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)
abbrev CompletionByClosedProductImage := @p252_l03 -- 252:3-7 denseRange_inclusion_iff

theorem p253_l18 :
    letI := Chapter09.axisMetric.toUniformSpace
    letI := Chapter09.axisMetric.toUniformSpace.toTopologicalSpace
    UniformCompletion (fun x : ℝ => (x,(0:ℝ))) ∧ UniformCompletion (id : ℝ → ℝ) ∧
      ¬ Nonempty (ℝ × ℝ ≃ₜ ℝ) :=
  ⟨@p251_l45 ℝ (ℝ × ℝ) inferInstance Chapter09.axisMetric _ Chapter09.example_9_2_1_axis.1,
    p251_l45 Chapter09.example_9_2_1_identity,
    Chapter09.example_9_2_1_distinct.1⟩
abbrev NonseparatedCompletionsCanDiffer := p253_l18 -- 253:16-18

private theorem denseComparison {u v : UniformSpace X} {D : Set X}
    (dense : @Dense X u.toTopologicalSpace D) (same : u.toTopologicalSpace = v.toTopologicalSpace)
    (restricted : u.comap ((↑) : D → X) = v.comap ((↑) : D → X)) : u ≤ v := by
  apply (theorem_11_2_1_a u v).mpr
  apply @problem_11_3_10 X X u v D dense id ((theorem_11_2_1_b u v).mp same.le)
  exact uniformContinuous_iff_le_comap.mpr restricted.le
theorem problem_11_5_203_b {u v : UniformSpace X} {D : Set X}
    (dense : @Dense X u.toTopologicalSpace D) (same : u.toTopologicalSpace = v.toTopologicalSpace)
    (restricted : u.comap ((↑) : D → X) = v.comap ((↑) : D → X)) : u = v :=
  le_antisymm (denseComparison dense same restricted)
    (denseComparison (same ▸ dense) same.symm restricted.symm)
abbrev EqualDenseRestrictionsWithoutSeparation := @problem_11_5_203_b -- 256:12
theorem corollary_11_5_2 {u v : UniformSpace X} [@T0Space X u.toTopologicalSpace]
    [@T0Space X v.toTopologicalSpace] {D : Set X} (dense : @Dense X u.toTopologicalSpace D)
    (same : u.toTopologicalSpace = v.toTopologicalSpace)
    (restricted : u.comap ((↑) : D → X) = v.comap ((↑) : D → X)) : u = v :=
  problem_11_5_203_b dense same restricted
abbrev SeparatedDenseRestrictionRigidity := @corollary_11_5_2 -- 254:17-27
theorem problem_11_5_2 [UniformSpace Y] [UniformSpace Z] {u v : UniformSpace X}
    (_same : EquivalentUniformities u v) {e : X → Y} {f : X → Z}
    (left : @UniformCompletion X Y u _ e) (right : @UniformCompletion X Z v _ f) :
    u ≤ v ↔ ∃ g : Y → Z, UniformContinuous g ∧ g ∘ e = f := by
  haveI := right.1
  have pull := right.2.1.toIsUniformInducing.comap_uniformSpace
  letI := u
  constructor
  · intro finer
    exact p251_l48 left (f := f) (uniformContinuous_iff_le_comap.mpr (finer.trans_eq pull.symm))
  · rintro ⟨g,uniform,agrees⟩
    have composite := uniform.comp left.2.1.uniformContinuous
    rw [agrees] at composite
    exact (uniformContinuous_iff_le_comap.mp composite).trans_eq pull
abbrev UniformOrderByCompletionMaps := @problem_11_5_2 -- 254:37-41 IsUniformInducing.uniformContinuous_iff
theorem problem_11_5_201_general [UniformSpace Y] [UniformSpace Z] {d d' : MetricSpace X}
    (same : d.toUniformSpace = d'.toUniformSpace) {e : X → Y} {f : X → Z}
    (left : @SeparatedCompletion X Y d.toUniformSpace _ e)
    (right : @SeparatedCompletion X Z d'.toUniformSpace _ f) :
    ∃ h : Y ≃ᵤ Z, h ∘ e = f := by
  rw [same] at left
  exact theorem_11_5_6_b left right
abbrev UniformlyEquivalentMetricsHaveEquivalentCompletions := @problem_11_5_201_general -- 256:3-5

theorem problem_11_5_3 :
    ∃ u : UniformSpace ℝ, @SeparableSpace ℝ u.toTopologicalSpace ∧
      ¬ @SecondCountableTopology ℝ u.toTopologicalSpace := by
  letI : TopologicalSpace ℝ := Chapter02.RightHalfOpenTopology
  haveI := Chapter05.example_5_3_2.1
  obtain ⟨u,same⟩ := theorem_11_4_5 (X := ℝ)
  exact ⟨u,same.symm ▸ Chapter05.example_5_3_1_b,same.symm ▸ Chapter05.example_5_3_1_c⟩
abbrev SeparableUniformNeedNotBeSecondCountable := problem_11_5_3 -- 254:42
theorem p248_l04 :
    ∃ u : UniformSpace ℝ, @FirstCountableTopology ℝ u.toTopologicalSpace ∧
      ¬ @PseudoMetrizableSpace ℝ u.toTopologicalSpace := by
  letI : TopologicalSpace ℝ := Chapter02.RightHalfOpenTopology
  haveI := Chapter05.example_5_3_2.1
  obtain ⟨u,same⟩ := theorem_11_4_5 (X := ℝ)
  refine ⟨u,same.symm ▸ Chapter05.example_5_3_1_a,?_⟩
  rw [same]
  intro metric
  exact Chapter05.example_5_3_1_d inferInstance
abbrev FirstCountableUniformNeedNotBePseudometrizable := p248_l04 -- 247:48-248:5
end Wilansky.TopologyForAnalysis.Chapter11
