import Wilansky.TopologyForAnalysis.Chapter04.Refinements
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Algebra.Indicator

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology TopologicalSpace Chapter02 Chapter03
universe u
variable {X : Type u} {Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {f g : X → Y} {x : X}

theorem p071_l65 (f : ℝ → ℝ) (a : ℝ) : ContinuousAt f a ↔
    ∀ ε > 0, ∃ δ > 0, Ioo (a-δ) (a+δ) ⊆ f ⁻¹' Ioo (f a-ε) (f a+ε) := by
  simp only [← Real.ball_eq_Ioo,Metric.continuousAt_iff,subset_def,mem_preimage,Metric.mem_ball]
abbrev RealContinuityByIntervals := p071_l65
abbrev p072_l06 (f : X → Y) (x : X) := ContinuousAt f x
abbrev PointContinuity := @p072_l06
theorem p072_l08 : Continuous f ↔ ∀ x, ContinuousAt f x := continuous_iff_continuousAt
abbrev EverywhereContinuous := @p072_l08
theorem theorem_4_2_1 : Continuous f ↔ ∀ U, IsOpen U → IsOpen (f ⁻¹' U) := continuous_def
abbrev ContinuityByOpenPreimages := @theorem_4_2_1

theorem example_4_2_1 [IndiscreteTopology X] [T0Space Y] (continuous : Continuous f)
    (x y : X) : f x = f y := by
  have same : Inseparable x y := by
    change 𝓝 x = 𝓝 y
    rw [IndiscreteTopology.nhds_eq,IndiscreteTopology.nhds_eq]
  exact (same.map continuous).eq
abbrev IndiscreteSourceForcesConstant := @example_4_2_1

theorem lemma_4_2_1_a (preserves : ∀ S, f '' closure S ⊆ closure (f '' S)) :
    Continuous f := continuous_iff_image_closure_subset_closure_image.2 preserves
abbrev ClosureInclusionSuffices := @lemma_4_2_1_a

theorem lemma_4_2_1_b (failure : ¬ ContinuousAt f x) :
    ∃ S, x ∉ S ∧ x ∈ closure S ∧ f x ∉ closure (f '' S) := by
  change ¬ ∀ ⦃U : Set Y⦄, U ∈ 𝓝 (f x) → f ⁻¹' U ∈ 𝓝 x at failure
  push Not at failure
  obtain ⟨U,near,missing⟩ := failure
  have valueInside : f x ∈ U := mem_of_mem_nhds near
  refine ⟨(f ⁻¹' U)ᶜ,fun outside => outside valueInside,?_,?_⟩
  · apply mem_closure_iff_nhds.2
    intro N around
    by_contra empty
    exact missing (mem_of_superset around fun y inside => Classical.byContradiction fun outside =>
      empty ⟨y,inside,outside⟩)
  · intro adherent
    obtain ⟨_,inside,y,outside,rfl⟩ := mem_closure_iff_nhds.1 adherent U near
    exact outside inside
abbrev DiscontinuityWitnessByClosure := @lemma_4_2_1_b

def filterTest (f : X → Y) (x : X) (y : Y) :=
  ∀ (F : Filter X) [F.NeBot], F ≤ 𝓝 x → map f F ≤ 𝓝 y
def netTest (f : X → Y) (x : X) (y : Y) :=
  ∀ (D : Type u) [Preorder D] [IsDirectedOrder D] [Nonempty D] (net : D → X),
    Tendsto net atTop (𝓝 x) → Tendsto (f ∘ net) atTop (𝓝 y)

theorem problem_4_2_101 (y : Y) : netTest f x y ↔ filterTest f x y := by
  constructor
  · intro preserves F proper limit
    obtain ⟨inhabited,directed⟩ := example_3_4_6_a (p052_l50 F)
    have mapped := preserves (CanonicalIndex F.sets) CanonicalNet ((canonicalMap F).le.trans limit)
    rw [← canonicalMap F,Filter.map_map]
    exact mapped
  · intro preserves D order directed inhabited net limit
    have mapped := preserves (map net atTop) limit
    rw [Filter.map_map] at mapped
    exact mapped
abbrev FunctionLimitsByNetsOrFilters := @problem_4_2_101

theorem problem_4_2_20 (preserves : filterTest f x (f x)) : ContinuousAt f x :=
  preserves (𝓝 x) le_rfl
abbrev NeighborhoodFilterSuffices := @problem_4_2_20
theorem theorem_4_2_2 : (ContinuousAt f x ↔ filterTest f x (f x)) ∧
    (filterTest f x (f x) ↔ netTest f x (f x)) :=
  ⟨⟨fun continuous _ _ limit => continuous.mono_left limit,problem_4_2_20⟩,
    (problem_4_2_101 _).symm⟩
abbrev ContinuityByFiltersAndNets := @theorem_4_2_2
theorem p072_l54 (F : Filter X) [F.NeBot] (f : X → Y) :
    IsFilterBase (DirectImages f F.sets) := problem_3_2_5_a f (p052_l50 F)
abbrev MappedFilterFamilyIsBase := @p072_l54
theorem p073_l10 {D : Type*} [Preorder D] [Nonempty D] [IsDirectedOrder D]
    (net : D → X) (f : X → Y) :
    BaseFilter (p072_l54 (map net atTop) f) = map (f ∘ net) atTop :=
  (imageBaseFilter _ _).trans (by rw [originalBase,Filter.map_map])
abbrev ImageBaseGeneratesMappedNet := @p073_l10
abbrev p073_l34 (f : X → Y) (x : X) (y : Y) := Tendsto f (𝓝 x) (𝓝 y)
abbrev UnpuncturedLimit := @p073_l34
theorem p073_l38 : ContinuousAt f x ↔ UnpuncturedLimit f x (f x) := Iff.rfl
abbrev ContinuityAsUnpuncturedLimit := @p073_l38

theorem problem_4_2_6 : ContinuousAt f x ↔ ∀ (B : Set (Set X)) (base : IsFilterBase B),
    BaseLimit base x → BaseLimit (problem_3_2_5_a f base) (f x) := by
  constructor
  · intro continuous B base limit
    change BaseFilter (problem_3_2_5_a f base) ≤ 𝓝 (f x)
    rw [imageBaseFilter f base]
    exact continuous.mono_left limit
  · intro preserves
    have mapped := preserves _ (p052_l50 (𝓝 x)) (originalBase (𝓝 x)).le
    change BaseFilter (problem_3_2_5_a f (p052_l50 (𝓝 x))) ≤ 𝓝 (f x) at mapped
    rw [imageBaseFilter f (p052_l50 (𝓝 x)),originalBase] at mapped
    exact mapped
abbrev ContinuityByFilterBases := @problem_4_2_6

theorem problem_4_2_33 : ContinuousAt f x ↔
    ∀ (D : Type u) [Preorder D] [IsDirectedOrder D] [Nonempty D] (net : D → X),
      (∀ i, net i ≠ x) → Tendsto net atTop (𝓝 x) → Tendsto (f ∘ net) atTop (𝓝 (f x)) := by
  refine ⟨fun continuous _ _ _ _ _ _ limit => continuous.tendsto.comp limit,fun preserves => ?_⟩
  by_contra failure
  obtain ⟨S,outside,adherent,missing⟩ := lemma_4_2_1_b failure
  obtain ⟨D,order,directed,inhabited,net,inside,limit⟩ := (theorem_3_4_2 S x).1 adherent
  exact missing (isClosed_closure.mem_of_tendsto
    (preserves D net (fun i equal => outside (equal ▸ inside i)) limit)
    (Eventually.of_forall fun i => subset_closure (mem_image_of_mem _ (inside i))))
abbrev PuncturedNetContinuityTest := @problem_4_2_33

abbrev p073_l41 (f : X → Y) (S : Set X) := S.restrict f
abbrev RestrictMap := @p073_l41
theorem p073_l44 (continuous : Continuous f) (S : Set X) : Continuous (S.restrict f) :=
  continuous.comp continuous_subtype_val
abbrev ContinuousRestriction := @p073_l44
theorem theorem_4_2_3 (continuous : Continuous f) {A : Set X} {B : Set Y} (into : MapsTo f A B) :
    Continuous (into.restrict f A B) :=
  (p073_l44 continuous A).subtype_mk fun x => into x.property
abbrev ContinuousRestrictedRange := @theorem_4_2_3
theorem theorem_4_2_4 : Continuous f ↔ ∀ S, f '' closure S ⊆ closure (f '' S) :=
  continuous_iff_image_closure_subset_closure_image
abbrev ContinuityByClosure := @theorem_4_2_4
theorem theorem_4_2_5 (t s : TopologicalSpace X) : t ≤ s ↔ Continuous[t,s] id :=
  continuous_id_iff_le.symm
abbrev ContinuousIdentityByRefinement := @theorem_4_2_5

theorem theorem_4_2_7 {g : Y → Z} (first : Continuous f) (second : Continuous g) :
    Continuous (g ∘ f) := second.comp first
abbrev ContinuousComposition := @theorem_4_2_7

theorem problem_4_2_1 {t t' : TopologicalSpace X} {s s' : TopologicalSpace Y}
    (continuous : Continuous[t,s] f) (finer : t' ≤ t) (coarser : s ≤ s') : Continuous[t',s'] f :=
  continuous_def.2 fun U opened => finer _ (continuous_def.1 continuous U (coarser _ opened))
abbrev RefineSourceCoarsenTarget := @problem_4_2_1
theorem problem_4_2_2_a (f : X → Y) : Continuous[⊥,inferInstance] f :=
  continuous_def.2 fun _ _ => trivial
abbrev DiscreteSourceContinuous := @problem_4_2_2_a
theorem problem_4_2_2_b (f : X → Y) : Continuous[inferInstance,⊤] f := by
  apply continuous_def.2
  intro U opened
  rcases (TopologicalSpace.isOpen_top_iff U).1 opened with rfl | rfl <;> simp
abbrev IndiscreteTargetContinuous := @problem_4_2_2_b
theorem problem_4_2_3 (y : Y) : Continuous (fun _ : X => y) := continuous_const
abbrev ConstantMapContinuous := @problem_4_2_3
theorem problem_4_2_4 : Continuous f ↔ ∀ S, IsClosed S → IsClosed (f ⁻¹' S) :=
  continuous_iff_isClosed
abbrev ContinuityByClosedPreimages := @problem_4_2_4
theorem problem_4_2_7_a [T2Space Y] (first : Continuous f) (second : Continuous g) :
    IsClosed {x | f x = g x} := isClosed_eq first second
abbrev ClosedEqualizer := @problem_4_2_7_a
theorem problem_4_2_7_b [T2Space Y] (first : Continuous f) (second : Continuous g)
    {S : Set X} (dense : Dense S) (agree : EqOn f g S) : f = g :=
  funext fun x => (agree.closure first second) (dense x)
abbrev ContinuousMapsDeterminedOnDenseSet := @problem_4_2_7_b

theorem problem_4_2_8 : Continuous[⊤,⊤] (@id Bool) ∧ Continuous[⊤,⊤] (fun _ : Bool => true) ∧
    @Dense Bool ⊤ {true} ∧ EqOn id (fun _ => true) {true} ∧
    id ≠ (fun _ : Bool => true) ∧ ¬ IsClosed[⊤] {x : Bool | id x = true} := by
  letI : TopologicalSpace Bool := ⊤
  have full (U : Set Bool) (opened : IsOpen U) (inhabited : U.Nonempty) :=
    ((TopologicalSpace.isOpen_top_iff _).1 opened).resolve_left inhabited.ne_empty
  refine ⟨continuous_id,continuous_const,dense_iff_inter_open.2 ?_,fun _ same => same,
    fun equal => by have := congrFun equal false; simp at this,fun closed => ?_⟩
  · intro U opened inhabited; rw [full _ opened inhabited]; simp
  · have whole := full _ closed.isOpen_compl ⟨false,by simp⟩
    exact (show true ∈ {x : Bool | id x = true}ᶜ by rw [whole]; trivial) rfl
abbrev IndiscreteEqualizerCounterexample := problem_4_2_8
theorem problem_4_2_9 {S : Set X} (dense : Dense S) (continuous : Continuous f)
    (onto : Function.Surjective f) : Dense (f '' S) := by
  intro y; obtain ⟨x,rfl⟩ := onto y
  exact (theorem_4_2_4.1 continuous S) (mem_image_of_mem _ (dense x))
abbrev ContinuousSurjectionCarriesDensity := @problem_4_2_9
def p077_l34 (f : X → Y) (x : X) := ∀ s : Sequence X,
  SequenceLimit s x → SequenceLimit (f ∘ s) (f x)
abbrev SequentialContinuityAt := @p077_l34
theorem problem_4_2_10 [FirstCountableTopology X] : Continuous f ↔ SeqContinuous f :=
  continuous_iff_seqContinuous
abbrev FirstCountableSequentialTest := @problem_4_2_10
theorem problem_4_2_11 : @SeqContinuous ℝ ℝ (CocountableTopology ℝ) ⊥ id ∧
    ¬ Continuous[CocountableTopology ℝ,⊥] id := by
  obtain ⟨preserves,notFiner,_⟩ := problem_3_1_10 ℝ
  exact ⟨fun {_ _} limit => preserves _ _ limit,fun continuous =>
    notFiner (continuous_id_iff_le.1 continuous)⟩
abbrev SequentialDoesNotImplyContinuous := problem_4_2_11
theorem problem_4_2_12_a {M : Type*} [PseudoMetricSpace M] (a : M) :
    Continuous (fun x => dist x a) := continuous_id.dist continuous_const
abbrev ContinuousDistanceFromPoint := @problem_4_2_12_a
theorem problem_4_2_12_b {M : Type*} [PseudoMetricSpace M] (A : Set M) :
    Continuous (fun x => Metric.infDist x A) := Metric.continuous_infDist_pt A
abbrev ContinuousDistanceFromSet := @problem_4_2_12_b
theorem problem_4_2_13 {S : Set Y} {f : X → S} (continuous : Continuous f) :
    Continuous (fun x => (f x : Y)) := continuous_subtype_val.comp continuous
abbrev EnlargeRangeContinuously := @problem_4_2_13
theorem problem_4_2_17 {S : Set X} (restricted : Continuous (S.restrict f)) (inside : x ∈ S)
    {N : Set Y} (near : N ∈ 𝓝 (f x)) : ∃ V ∈ 𝓝 x, f '' (V ∩ S) ⊆ N := by
  have within := continuousOn_iff_continuous_restrict.2 restricted x inside
  obtain ⟨V,opened,member,smaller⟩ := mem_nhdsWithin.1 (within.preimage_mem_nhdsWithin near)
  exact ⟨V,opened.mem_nhds member,image_subset_iff.2 smaller⟩
abbrev RestrictedNeighborhoodImage := @problem_4_2_17
theorem problem_4_2_117 (preserves : ∀ x, (𝓝 x).map f ≤ 𝓝 (f x)) : Continuous f :=
  continuous_iff_continuousAt.2 preserves
abbrev NeighborhoodImageCriterion := @problem_4_2_117

end Wilansky.TopologyForAnalysis.Chapter04
