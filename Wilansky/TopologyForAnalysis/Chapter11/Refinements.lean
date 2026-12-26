import Wilansky.TopologyForAnalysis.Chapter11.CountableTests
import Wilansky.TopologyForAnalysis.Chapter08.Oscillation
import Wilansky.TopologyForAnalysis.Chapter08.Zeros

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace TopologicalSpace Chapter08
open scoped Uniformity
variable {X : Type*}

theorem example_11_4_1 [d : MetricSpace X] :
    let u := d.toUniformSpace ⊓ RealUniformity X
    u.toTopologicalSpace = d.toUniformSpace.toTopologicalSpace ∧ @CompleteSpace X u := by
  have same : (d.toUniformSpace ⊓ RealUniformity X).toTopologicalSpace =
      d.toUniformSpace.toTopologicalSpace := by
    change d.toUniformSpace.toTopologicalSpace ⊓ (RealUniformity X).toTopologicalSpace = _
    rw [example_11_4_4_b,inf_idem]
  refine ⟨same,@CompleteSpace.mk X (d.toUniformSpace ⊓ RealUniformity X) ?_⟩
  intro F small
  obtain ⟨ordinary,real⟩ :=
    (cauchy_inf_uniformSpace (u := d.toUniformSpace) (v := RealUniformity X)).mp small
  haveI := ordinary.1
  let embed := ((↑) : X → Completion X)
  obtain ⟨z,limit⟩ := CompleteSpace.complete (ordinary.map (Completion.uniformContinuous_coe X))
  have inside : z ∈ range embed := by
    by_contra outside
    have positive (x : X) : dist (embed x) z ≠ 0 :=
      dist_ne_zero.mpr (fun equal => outside ⟨x,equal⟩)
    let test : C(X,ℝ) := ⟨fun x => (dist (embed x) z)⁻¹,
      ((Completion.continuous_coe X).dist continuous_const).inv₀ positive⟩
    obtain ⟨b,finite⟩ := CompleteSpace.complete
      (@Cauchy.map X ℝ (RealUniformity X) _ F test real (realTestUniform test))
    have zero : Tendsto (fun x => dist (embed x) z) F (𝓝 0) := by
      simpa only [dist_self] using
        (show Tendsto embed F (𝓝 z) from limit).dist (tendsto_const_nhds (x := z))
    have product := zero.mul (show Tendsto test F (𝓝 b) from finite)
    have one : Tendsto (fun _ : X => (1:ℝ)) F (𝓝 (0*b)) :=
      product.congr' (.of_forall fun x => mul_inv_cancel₀ (positive x))
    exact one_ne_zero ((tendsto_nhds_unique tendsto_const_nhds one).trans (zero_mul _))
  obtain ⟨x,rfl⟩ := inside
  refine ⟨x,?_⟩
  rw [same,(Completion.isUniformEmbedding_coe X).isEmbedding.toIsInducing.nhds_eq_comap]
  exact map_le_iff_le_comap.mp limit
abbrev CompleteCompatibleMetricAndRealTestRefinement := @example_11_4_1 -- 241:40-242:5 Completion.uniformContinuous_coe

theorem problem_11_4_124 [MetricSpace X] [CountablyCompactSpace X] : CompactSpace X := by
  obtain ⟨same,complete⟩ := example_11_4_1 (X := X)
  by_contra failure
  exact problem_11_3_21_b failure _ (Eq.symm same) complete
abbrev CountablyCompactMetricCompact := @problem_11_4_124 -- 247:23-24

theorem p242_l31 [t : TopologicalSpace X]
    (unique : ∃! u : UniformSpace X, u.toTopologicalSpace = t) : Chapter04.Pseudocompact X := by
  obtain ⟨u,compatible,only⟩ := unique
  subst t
  letI := u
  obtain ⟨v,same,small⟩ := problem_11_4_125 (u := u)
  rw [only v (show v.toTopologicalSpace = u.toTopologicalSpace from
    (show u.toTopologicalSpace = v.toTopologicalSpace from same).symm)] at small
  clear same v
  intro f
  have uniform := (problem_11_4_9_b f).mp (only _ ((problem_11_4_9_a f).mpr f.continuous))
  change BddAbove (range f) ∧ BddBelow (range f)
  simpa only [image_univ] using problem_11_3_9_b small uniform
abbrev UniqueUniformityForcesPseudocompactness := @p242_l31 -- 242:31-32

theorem problem_11_2_3_hint :
    ¬ UniformContinuous (fun x : Ioc (0:ℝ) 1 => Real.sin x.val⁻¹) :=
  problem_8_3_201_nonuniform
abbrev OscillationAtMissingEndpoint := problem_11_2_3_hint -- 231:48-49 =problem_8_3_201_nonuniform

theorem problem_11_3_103_a :
    ¬ Dense endpoints ∧ CompleteSpace endpoints ∧
      UniformContinuous (id : endpoints → endpoints) ∧
      ¬ ∃ r : unitInterval → endpoints, UniformContinuous r ∧ ∀ x : endpoints, r x = x := by
  have compact : IsCompact endpoints := ((finite_singleton _).insert _).isCompact
  refine ⟨problem_8_5_5.2.2,compact.isComplete.completeSpace_coe,uniformContinuous_id,?_⟩
  rintro ⟨r,uniform,fixes⟩
  exact endpointsDisconnected ((Chapter04.example_4_2_6
    (show Chapter04.Retraction r from ⟨uniform.continuous,fixes⟩)).denseRange.preconnectedSpace uniform.continuous)
abbrev EndpointIdentityCannotExtend := problem_11_3_103_a -- 238:31-32

theorem problem_11_3_103_b :
    DenseRange ((↑) : ℚ → ℝ) ∧ ¬ CompleteSpace ℚ ∧
      ¬ ∃ r : ℝ → ℚ, UniformContinuous r ∧ ∀ q : ℚ, r q = q := by
  have missing : Real.sqrt 2 ∉ range ((↑) : ℚ → ℝ) := irrational_sqrt_two
  have notClosed : ¬ IsClosed (range ((↑) : ℚ → ℝ)) :=
    fun closed => missing (closed.closure_subset (Rat.denseRange_cast _))
  refine ⟨Rat.denseRange_cast,fun complete => notClosed
    ((completeSpace_iff_isComplete_range Rat.isUniformEmbedding_coe_real.isUniformInducing).mp complete).isClosed,?_⟩
  rintro ⟨r,uniform,fixes⟩
  have agrees : ((↑) : ℚ → ℝ) ∘ r = id :=
    Rat.denseRange_cast.equalizer (Rat.continuous_coe_real.comp uniform.continuous)
      continuous_id (funext fun q => congrArg ((↑) : ℚ → ℝ) (fixes q))
  exact missing ⟨_,congrFun agrees _⟩
abbrev RationalIdentityCannotExtend := problem_11_3_103_b -- 238:32-35

private theorem segmentNotCircle : ¬ Nonempty (unitInterval ≃ₜ Circle) := by
  rintro ⟨h⟩
  let turn := fun x : unitInterval => h.symm (-(h x))
  let gap := fun x : unitInterval => x.val - (turn x).val
  have continuous : Continuous gap := continuous_subtype_val.sub
    (continuous_subtype_val.comp (h.symm.continuous.comp h.continuous.neg))
  obtain ⟨x,_,fixed⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ 1 from zero_le_one)
    continuous.continuousOn (show (0:ℝ) ∈ Icc (gap 0) (gap 1) from
      ⟨sub_nonpos.mpr (turn 0).property.1,sub_nonneg.mpr (turn 1).property.2⟩)
  have same : turn x = x := Subtype.ext (sub_eq_zero.mp fixed).symm
  have opposite : -h x = h x := (h.apply_symm_apply _).symm.trans (congrArg h same)
  have zero : (h x : ℂ) = 0 := by
    have equal : -(h x : ℂ) = (h x : ℂ) := congrArg ((↑) : Circle → ℂ) opposite
    linear_combination -equal / 2
  exact Circle.coe_ne_zero _ zero

theorem problem_11_3_104 :
    ∃ e : interiorSegment → unitInterval, ∃ f : interiorSegment → Circle,
      DenseRange e ∧ DenseRange f ∧ IsEmbedding e ∧ IsEmbedding f ∧
      CompleteSpace unitInterval ∧ CompleteSpace Circle ∧
      ¬ Nonempty (unitInterval ≃ₜ Circle) :=
  ⟨segmentIn,circleIn,example_8_4_1_interval.1.2.2,example_8_4_1_circle.1.1.2.2,
    example_8_4_1_interval.1.2.1,example_8_4_1_circle.1.1.2.1,inferInstance,inferInstance,
    segmentNotCircle⟩
abbrev HomeomorphicDenseCopiesDifferentCompactCompletions := problem_11_3_104 -- 238:36-39

theorem problem_11_3_104_hint :
    UniformContinuous circleIn ∧ IsEmbedding circleIn ∧
    ¬ Nonempty (↥interiorSegment ≃ᵤ ↥(range circleIn)) := by
  have wrapUniform := CompactSpace.uniformContinuous_of_continuous Chapter06.wrapContinuous
  refine ⟨wrapUniform.comp (p251_l45 Chapter09.example_9_2_2_interval).2.1.uniformContinuous,
    example_8_4_1_circle.1.1.2.1,?_⟩
  rintro ⟨e⟩
  let segment := completionPackage (show SeparatedCompletion segmentIn from
    ⟨p251_l45 Chapter09.example_9_2_2_interval,inferInstance⟩)
  let circle := completionPackage
    (show SeparatedCompletion (Subtype.val : range circleIn → Circle) from
      ⟨⟨inferInstance,isUniformEmbedding_subtype_val,
        (show Dense (range circleIn) from example_8_4_1_circle.1.1.2.2).denseRange_val⟩,inferInstance⟩)
  have extended : unitInterval ≃ᵤ Circle := segment.mapEquiv circle e
  exact segmentNotCircle ⟨extended.toHomeomorph⟩
abbrev UniformWrappingDoesNotGiveUniformEquivalence := problem_11_3_104_hint -- 238:38-42

theorem problem_11_3_104_puncture (p : Circle) :
    (∃ f : interiorSegment → Circle, UniformContinuous f ∧ IsEmbedding f ∧ range f = {p}ᶜ) ∧
    ¬ Nonempty (↥interiorSegment ≃ᵤ ↥({p}ᶜ : Set Circle)) := by
  let rotation := Homeomorph.mulLeft (p * (Chapter06.wrap 0)⁻¹)
  have sends : rotation (Chapter06.wrap 0) = p := inv_mul_cancel_right _ _
  have image : range (rotation ∘ circleIn) = {p}ᶜ := by
    rw [range_comp,example_8_4_1_circle.2]
    ext z
    constructor
    · rintro ⟨y,away,rfl⟩ same
      exact away (rotation.injective ((show rotation y = p from same).trans sends.symm))
    · intro away
      refine ⟨rotation.symm z,fun hit => away ?_,rotation.apply_symm_apply z⟩
      exact (rotation.apply_symm_apply z).symm.trans
        ((congrArg rotation (show rotation.symm z = Chapter06.wrap 0 from hit)).trans sends)
  have dense : Dense ({p}ᶜ : Set Circle) := by
    rw [← image]
    exact rotation.surjective.denseRange.comp example_8_4_1_circle.1.1.2.2 rotation.continuous
  refine ⟨⟨rotation ∘ circleIn,(CompactSpace.uniformContinuous_of_continuous
    rotation.continuous).comp problem_11_3_104_hint.1,
    rotation.isEmbedding.comp problem_11_3_104_hint.2.1,image⟩,?_⟩
  rintro ⟨equivalence⟩
  let segment := completionPackage (show SeparatedCompletion segmentIn from
    ⟨p251_l45 Chapter09.example_9_2_2_interval,inferInstance⟩)
  have extended : unitInterval ≃ᵤ Circle := segment.mapEquiv (densePackage dense) equivalence
  exact segmentNotCircle ⟨extended.toHomeomorph⟩
abbrev UniformWrappingAtAnyPuncture := problem_11_3_104_puncture -- 238:39-42

theorem problem_11_5_101_a [t : TopologicalSpace X]
    (tests : ∀ S : Set X, IsClosed S → ∀ x ∉ S, ∃ t' : TopologicalSpace X,
      t ≤ t' ∧ @RegularSpace X t' ∧ x ∉ closure[t'] S) : RegularSpace X := by
  constructor
  intro S x closed outside
  obtain ⟨t',coarse,regular,miss⟩ := tests S closed x outside
  have split : Disjoint (@nhdsSet X t' S) (@nhds X t' x) :=
    (@disjoint_nhdsSet_nhds X t' _ x S).mpr miss
  exact split.mono (fun A near => (@mem_nhdsSet_iff_forall X t A S).mpr fun y hit =>
    nhds_mono coarse ((@mem_nhdsSet_iff_forall X t' A S).mp near y hit)) (nhds_mono coarse)
abbrev RegularityFromCoarserLocalSeparations := @problem_11_5_101_a -- 254:43-47
theorem problem_11_5_101_b [t : TopologicalSpace X]
    (tests : ∀ S : Set X, IsClosed S → ∀ x ∉ S, ∃ t' : TopologicalSpace X,
      t ≤ t' ∧ @CompletelyRegularSpace X t' ∧ x ∉ closure[t'] S) : CompletelyRegularSpace X := by
  constructor
  intro x S closed outside
  obtain ⟨t',coarse,regular,miss⟩ := tests S closed x outside
  obtain ⟨f,continuous,zero,one⟩ := regular.completely_regular x _ isClosed_closure miss
  exact ⟨f,@Continuous.comp X X unitInterval t t' _ id f continuous (continuous_id_of_le coarse),
    zero,one.mono subset_closure⟩
abbrev CompleteRegularityFromCoarserLocalSeparations := @problem_11_5_101_b -- 254:43-47
end Wilansky.TopologyForAnalysis.Chapter11
