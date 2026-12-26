import Wilansky.TopologyForAnalysis.Chapter12.IntervalLimits
import Wilansky.TopologyForAnalysis.Chapter09.SequenceModel

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology Chapter09

variable {G : Type*} [Group G] [m : PseudoMetricSpace G] [IsTopologicalGroup G]

private theorem multiplyCauchy (left : LeftInvariant (dist : G → G → ℝ))
    {F L : Filter G} (first : Cauchy F) (second : Cauchy L) : Cauchy (productFilter F L) := by
  rw [example_12_1_7 left] at first second ⊢
  exact lemma_12_2_4_left first second

private def wordProduct (left : LeftInvariant (dist : G → G → ℝ))
    (x y : CauchyWords G) : CauchyWords G := by
  refine ⟨fun n => wordTerms x n * wordTerms y n,?_⟩
  have close := multiplyCauchy left x.property y.property
  apply close.mono' (by change (map _ atTop).NeBot; infer_instance)
  have pair := (tendsto_map (f := wordTerms x) (x := atTop)).prodMk
    (tendsto_map (f := wordTerms y) (x := atTop))
  exact (tendsto_map (f := fun p : G × G => p.1*p.2)).comp pair

private theorem multiplyTraces (left : LeftInvariant (dist : G → G → ℝ))
    (x y : CauchyWords G) :
    map (ConstantWord : G → CauchyWords G)
      (productFilter (comap ConstantWord (𝓝 x)) (comap ConstantWord (𝓝 y))) ≤
      𝓝 (wordProduct left x y) := by
  have dense : IsDenseInducing (ConstantWord : G → CauchyWords G) :=
    ⟨p196_l54.2.isUniformInducing.isInducing,p196_l56⟩
  have trace (z : CauchyWords G) : Cauchy (comap ConstantWord (𝓝 z)) := by
    haveI := dense.comap_nhds_neBot z
    exact p196_l54.2.isUniformInducing.cauchy_map_iff.mp
      (cauchy_nhds.mono' (by infer_instance) map_comap_le)
  apply le_nhds_of_cauchy_adhp ((multiplyCauchy left (trace x) (trace y)).map
    p196_l54.2.uniformContinuous)
  have terms (z : CauchyWords G) : Tendsto (wordTerms z) atTop (comap ConstantWord (𝓝 z)) :=
    tendsto_comap_iff.mpr (p197_l04 z)
  have joint := (terms x).prodMk (terms y)
  have product : Tendsto (wordTerms (wordProduct left x y)) atTop
      (productFilter (comap ConstantWord (𝓝 x)) (comap ConstantWord (𝓝 y))) :=
    (tendsto_map (f := fun p : G × G => p.1*p.2)).comp joint
  exact (show (map (ConstantWord ∘ wordTerms (wordProduct left x y)) atTop).NeBot from
    inferInstance).mono (le_inf (p197_l04 _) (tendsto_map.comp product))

private theorem wordProductContinuous (left : LeftInvariant (dist : G → G → ℝ)) :
    Continuous (fun p : CauchyWords G × CauchyWords G => wordProduct left p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,y⟩
  apply (closed_nhds_basis _).tendsto_right_iff.mpr
  rintro K ⟨near,closed⟩
  obtain ⟨A,first,B,second,inside⟩ := mem_prod_iff.mp
    (mem_map.mp (mem_map.mp (multiplyTraces left x y near)))
  obtain ⟨U,around,smallU⟩ := mem_comap.mp first
  obtain ⟨V,close,smallV⟩ := mem_comap.mp second
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (interior_mem_nhds.mpr around)
    (interior_mem_nhds.mpr close)] with pair member
  apply closed.mem_of_tendsto (p197_l04 (wordProduct left pair.1 pair.2))
  filter_upwards [(p197_l04 pair.1).eventually_mem (mem_interior_iff_mem_nhds.mp member.1),
    (p197_l04 pair.2).eventually_mem (mem_interior_iff_mem_nhds.mp member.2)] with n hitU hitV
  exact inside (show (wordTerms pair.1 n,wordTerms pair.2 n) ∈ A ×ˢ B from
    ⟨smallU hitU,smallV hitV⟩)

theorem problem_12_2_203 (left : LeftInvariant (dist : G → G → ℝ)) :
    Completes (ConstantWord : G → CauchyWords G) ∧
    ∃ op : CauchyWords G → CauchyWords G → CauchyWords G,
      Continuous (fun p : CauchyWords G × CauchyWords G => op p.1 p.2) ∧
      (∀ x y z, op (op x y) z = op x (op y z)) ∧
      ∀ a b : G, op (ConstantWord a) (ConstantWord b) = ConstantWord (a*b) := by
  refine ⟨theorem_9_2_2 G,wordProduct left,wordProductContinuous left,?_,fun _ _ => rfl⟩
  exact fun x y z => Subtype.ext (funext fun n =>
    mul_assoc (wordTerms x n) (wordTerms y n) (wordTerms z n))
abbrev ContinuousAssociativeExtensionToLeftCauchyWords := @problem_12_2_203 -- 281:29-32

theorem problem_12_2_205_increasing :
    IsComplete (closure (asMap '' ascending)) ∧
    (∀ f ∈ closure (asMap '' ascending), ∀ g ∈ closure (asMap '' ascending),
      ContinuousMap.comp g f ∈ closure (asMap '' ascending)) ∧
    (∀ f g : IntervalGroup, asMap (f*g)⁻¹ = ContinuousMap.comp (asMap g⁻¹) (asMap f⁻¹)) ∧
    (fun g : IntervalGroup => asMap g⁻¹) '' ascending = asMap '' ascending := by
  refine ⟨isClosed_closure.isComplete,?_,fun _ _ => rfl,?_⟩
  · rw [problem_12_2_102_closure]
    rintro f ⟨endsF,monoF⟩ g ⟨endsG,monoG⟩
    exact ⟨⟨by simp [endsF.1,endsG.1],by simp [endsF.2,endsG.2]⟩,monoG.comp monoF⟩
  have inverse (g : IntervalGroup) (ascendingG : Monotone g) : Monotone g.symm := by
    intro x y ordered
    apply le_of_not_gt
    intro reversed
    have wrong := (ascendingG.strictMono_of_injective g.injective) reversed
    exact (not_lt_of_ge ordered) (by simpa using wrong)
  ext f
  exact ⟨fun ⟨g,member,equal⟩ => ⟨g⁻¹,inverse g member,equal⟩,
    fun ⟨g,member,equal⟩ => ⟨g⁻¹,inverse g member,by simpa⟩⟩
abbrev IncreasingIntervalCompletionUsesReversedComposition := problem_12_2_205_increasing -- 281:35-36

theorem problem_12_2_205 :
    let includeInverse := fun g : IntervalGroup => asMap g⁻¹
    @IsUniformInducing IntervalGroup IntervalMaps reverseUniformity _ includeInverse ∧
    Function.Injective includeInverse ∧ closure (range includeInverse) = closure (range asMap) ∧
    IsComplete (closure (range asMap)) ∧
    (∀ f ∈ closure (range asMap), ∀ g ∈ closure (range asMap),
      g.comp f ∈ closure (range asMap)) ∧
    ∀ f g, includeInverse (f*g) = (includeInverse g).comp (includeInverse f) := by
  intro includeInverse
  refine ⟨@IsUniformInducing.mk IntervalGroup IntervalMaps reverseUniformity _ includeInverse rfl,
    ?_, ?_, isClosed_closure.isComplete, ?_, fun _ _ => rfl⟩
  · intro f g equal
    exact inv_injective (Homeomorph.ext fun x => DFunLike.congr_fun equal x)
  · have same : range includeInverse = range asMap := by
      ext x
      exact ⟨fun ⟨f,equal⟩ => ⟨f⁻¹,equal⟩,fun ⟨f,equal⟩ => ⟨f⁻¹,by
        simpa [includeInverse] using equal⟩⟩
    rw [same]
  intro f nearF g nearG
  let reverse (p : IntervalMaps × IntervalMaps) := p.2.comp p.1
  have regular : Continuous reverse := ContinuousMap.continuous_comp'
  have near : (f,g) ∈ closure (range asMap ×ˢ range asMap) := by
    rw [closure_prod_eq]
    exact ⟨nearF,nearG⟩
  have closedUnder : MapsTo reverse (range asMap ×ˢ range asMap) (range asMap) := by
    rintro ⟨_,_⟩ ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
    exact ⟨b*a,rfl⟩
  exact closedUnder.closure regular near
abbrev FullIntervalGroupLeftCompletionByInverseMaps := problem_12_2_205 -- 281:35-36 ContinuousMap.continuous_comp'

end Wilansky.TopologyForAnalysis.Chapter12
