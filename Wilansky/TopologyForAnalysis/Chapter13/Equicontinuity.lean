import Wilansky.TopologyForAnalysis.Chapter13.UniformExamples
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.Normed.Operator.NormedSpace

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter13
open Set Topology TopologicalSpace Filter UniformSpace
open scoped Uniformity SetRel
variable {X Y F D : Type*} [UniformSpace Y] {read : F → X → Y}

theorem problem_13_2_202 [UniformSpace F] [UniformSpace X] :
    UniformContinuous (fun p : F × X => read p.1 p.2) ↔
      UniformEquicontinuous read ∧ UniformContinuous (UniformFun.ofFun ∘ read) := by
  constructor
  · intro joint
    constructor
    · intro U entourage
      obtain ⟨V,nearV,W,nearW,inside⟩ := entourageProd_subset (joint entourage)
      filter_upwards [nearW] with pair near f
      exact inside (show ((f,pair.1),(f,pair.2)) ∈ entourageProd V W from
        ⟨refl_mem_uniformity nearV,near⟩)
    · apply uniformContinuous_def.mpr
      intro A member
      obtain ⟨U,entourage,small⟩ := (UniformFun.hasBasis_uniformity X Y).mem_iff.mp member
      obtain ⟨V,nearV,W,nearW,inside⟩ := entourageProd_subset (joint entourage)
      filter_upwards [nearV] with pair near
      apply small
      intro x
      exact inside (show ((pair.1,x),(pair.2,x)) ∈ entourageProd V W from
        ⟨near,refl_mem_uniformity nearW⟩)
  · rintro ⟨common,maps⟩
    apply uniformContinuous_def.mpr
    intro U entourage
    obtain ⟨V,near,square⟩ := comp_mem_uniformity_sets entourage
    have functions := uniformContinuous_def.mp maps _
      ((UniformFun.hasBasis_uniformity X Y).mem_of_mem near)
    refine mem_of_superset (entourageProd_mem_uniformity functions (common V near)) ?_
    intro pair close
    exact square ⟨read pair.2.1 pair.1.2,close.1 pair.1.2,close.2 pair.2.1⟩
abbrev UniformJointCriterion := @problem_13_2_202 -- 308:19 | Uniform evaluation is equivalent to uniform equicontinuity and uniform dependence of the entire function on its parameter. | entourageProd_subset,UniformFun.hasBasis_uniformity

def commonSet (read : F → X → Y) (x : X) (V : SetRel Y Y) :=
  {y | ∀ f, (read f x,read f y) ∈ V}
theorem lemma_13_3_1 (read : F → X → Y) (x : X) (f : F) {U V : SetRel Y Y}
    (small : V ○ V ⊆ U) :
    MapsTo (fun pair : F × X => read pair.1 pair.2)
      (Window read {x} (ball (read f x) V) ×ˢ commonSet read x V) (ball (read f x) U) :=
  fun pair member => small ⟨read pair.1 x,member.1 (mem_singleton x),member.2 pair.1⟩
abbrev EvaluationRectangle := @lemma_13_3_1 -- 308:51-309:10 | A singleton window and common variation set form a rectangle controlled by a relational square.

variable [TopologicalSpace X]
abbrev p308_l32 := @EquicontinuousAt
abbrev CommonControlAt := @p308_l32 -- 308:31-34 | A common neighborhood controls all members at a fixed point. | =EquicontinuousAt
abbrev p308_l34 := @Equicontinuous
abbrev CommonControlEverywhere := @p308_l34 -- 308:34-35 | Equicontinuity requires common control at every point. | =Equicontinuous
theorem p309_l17 (x : X) :
    EquicontinuousAt read x ↔ ∀ V ∈ 𝓤 Y, commonSet read x V ∈ 𝓝 x := Iff.rfl
abbrev CommonSetNeighborhoodTest := @p309_l17 -- 309:15-18 | Equicontinuity at a point is the neighborhood condition on all common variation sets.

theorem p309_l13 (read : F → X → Y) (x : X) (f : F) {V : SetRel Y Y}
    (entourage : V ∈ 𝓤 Y) :
    Window read {x} (ball (read f x) V) ∈ @nhds _ (PointTopology read) f := by
  letI := PointTopology read
  have coordinate : Continuous (fun g => read g x) := (continuous_apply x).comp
    (show Continuous read from continuous_induced_dom)
  exact mem_of_superset (coordinate.continuousAt (x := f) (ball_mem_nhds _ entourage))
    fun _ near _ member => by obtain rfl := mem_singleton_iff.mp member; exact near
abbrev EntourageWindowIsPointNeighborhood := @p309_l13 -- 309:11-14 | A single evaluation pulls an entourage ball back to a product neighborhood.

theorem p309_l24 (common : Equicontinuous read) : Joint read (PointTopology read) univ := by
  rw [globalJoint]
  letI := PointTopology read
  apply continuous_iff_continuousAt.mpr
  rintro ⟨f,x⟩ G near
  obtain ⟨U,member,inside⟩ := UniformSpace.mem_nhds_iff.mp near
  obtain ⟨V,entourage,square⟩ := comp_mem_uniformity_sets member
  apply mem_map.mpr
  refine mem_of_superset (prod_mem_nhds (p309_l13 read x f entourage) (common x V entourage)) ?_
  intro pair hit
  exact inside (lemma_13_3_1 read x f square hit)
abbrev EquicontinuousPointEvaluationJoint := @p309_l24 -- 309:14-26 | Pointwise evaluation on an equicontinuous family is jointly continuous.
theorem theorem_13_3_1 (common : Equicontinuous read) {tests : Set (Set X)}
    (singletons : ∀ x, {x} ∈ tests) : Joint read (SetOpen read tests) univ :=
  problem_13_1_6 (p309_l24 common) (problem_13_1_4 read singletons)
abbrev JointEvaluationWithSingletonTests := @theorem_13_3_1 -- 309:19-26 | Equicontinuity gives joint evaluation for every test family containing singletons.

theorem problem_13_3_1 (common : Equicontinuous read) (f : F) : Continuous (read f) :=
  common.continuous f
abbrev EquicontinuityImpliesMemberContinuity := @problem_13_3_1 -- 311:25 | Individual continuity follows by retaining one member. | =Equicontinuous.continuous
theorem theorem_13_3_2 (common : Equicontinuous read) :
    PointTopology read = CompactTests read ∧
      CompactTests read = TestTopology read {K | IsCompact K} := by
  refine ⟨le_antisymm (lemma_13_1_2 fun K _ => ?_) (p299_l33 _),
    (theorem_13_2_3 common.continuous).symm⟩
  letI := PointTopology read
  have joint : Continuous (fun p : F × X => read p.1 p.2) := globalJoint.mp (p309_l24 common)
  exact joint.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
abbrev ThreeTopologiesOnEquicontinuousFamily := @theorem_13_3_2 -- 309:47-55 | Equicontinuity identifies pointwise, compact-open and compact-convergence topologies.
theorem problem_13_3_2 (common : Equicontinuous read) {tests : Set (Set X)}
    (singletons : ∀ x, {x} ∈ tests) (compact : ∀ K ∈ tests, IsCompact K) :
    SetOpen read tests = CompactTests read := by
  apply le_antisymm ((problem_13_1_4 read singletons).trans_eq (theorem_13_3_2 common).1)
  apply le_generateFrom_iff_subset_isOpen.mpr
  rintro _ ⟨K,member,G,opened,rfl⟩
  exact openWindow (compact K member) opened
abbrev IntermediateCompactTestsAgree := @problem_13_3_2 -- 311:26-29 | Any intervening family of compact tests containing all points gives the same open sets.
theorem theorem_13_3_3 {A : Set (X → Y)} (common : A.Equicontinuous) :
    (closure A).Equicontinuous := common.closure
abbrev PointClosurePreservesEquicontinuity := @theorem_13_3_3 -- 310:9-20 | Equicontinuity extends to the pointwise closure. | =Set.Equicontinuous.closure
theorem corollary_13_3_3 {l : Filter D} [l.NeBot] {family : D → X → Y} {f : X → Y}
    (common : Equicontinuous family) (pointwise : ∀ x, Tendsto (fun i => family i x) l (𝓝 (f x))) :
    Continuous f := (tendsto_pi_nhds.mpr pointwise).continuous_of_equicontinuous common
abbrev PointLimitOfEquicontinuousNet := @corollary_13_3_3 -- 310:21-28 | Pointwise limits along proper filters of equicontinuous families are continuous. | Filter.Tendsto.continuous_of_equicontinuous

theorem problem_13_3_201 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (forms : F → E →L[ℝ] ℝ) :
    Equicontinuous (fun i => ⇑(forms i)) ↔ ∃ bound, ∀ i, ‖forms i‖ ≤ bound :=
  (NormedSpace.equicontinuous_TFAE forms).out 1 5
abbrev EquicontinuousDualFamilyIffNormBounded := @problem_13_3_201 -- 311:47-48 | In the continuous real dual a single operator norm bound characterizes equicontinuity. | NormedSpace.equicontinuous_TFAE

end Wilansky.TopologyForAnalysis.Chapter13
