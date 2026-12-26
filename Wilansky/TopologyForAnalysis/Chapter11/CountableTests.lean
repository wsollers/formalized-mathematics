import Wilansky.TopologyForAnalysis.Chapter11.CompactOrders
import Wilansky.TopologyForAnalysis.Chapter08.Retracts
import Wilansky.TopologyForAnalysis.Chapter06.SorgenfreyPlane

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace TopologicalSpace Chapter08
open scoped Uniformity SetRel
variable {X : Type*}

theorem problem_11_4_107 :
    ¬ BetaUniformity ℝ ≤ (inferInstance : UniformSpace ℝ) ∧
    ¬ (inferInstance : UniformSpace ℝ) ≤ BetaUniformity ℝ := by
  refine ⟨problem_11_4_106 Chapter07.problem_7_2_2,fun finer => ?_⟩
  apply problem_8_5_116_counterexample.2.2
  apply problem_8_5_116_bounded
  intro f bounded
  exact @UniformContinuous.comp ℝ ℝ ℝ _ (BetaUniformity ℝ) _ f id
    ((problem_11_4_111 f).mpr bounded) (le_iff_uniformContinuous_id.mp finer)
abbrev EuclideanAndBetaIncomparable := problem_11_4_107 -- 245:63-246:15

theorem problem_11_4_115 [TopologicalSpace X] [T35Space X] {U : SetRel X X}
    (member : U ∈ 𝓤[RealUniformity X]) :
    ∃ family : Set (Set X), family.Countable ∧ ⋃₀ family = univ ∧
      ∀ A ∈ family, SmallOfOrder U A := by
  classical
  let tests := fun f : C(X,ℝ) => WeakUniformity (f : X → ℝ)
  obtain ⟨I,finite,V,known,rfl⟩ := (p240_l15 tests U).mp member
  haveI := finite.to_subtype
  let evaluate := fun x : X => fun i : I => i.val x
  have pullback (i : I) : ∃ W ∈ 𝓤 ℝ, Prod.map (i.val : X → ℝ) i.val ⁻¹' W ⊆ V i :=
    mem_comap.mp (known i)
  choose W entourage inside using pullback
  let diagonal := ⋂ i : I, Prod.map (fun z : I → ℝ => z i) (fun z : I → ℝ => z i) ⁻¹' W i
  have large : diagonal ∈ 𝓤 (I → ℝ) :=
    iInter_mem.mpr fun i => (problem_11_2_5 _).mp
      (Pi.uniformContinuous_proj (fun _ : I => ℝ) i) _ (entourage i)
  obtain ⟨root,valid,symmetric,short⟩ := comp_symm_of_uniformity large
  obtain ⟨D,countable,covered⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun y => ball y root) (fun y => ball_mem_nhds y valid)
  refine ⟨(fun y => evaluate ⁻¹' ball y root) '' D,countable.image _,eq_univ_of_forall ?_,?_⟩
  · intro x
    obtain ⟨y,center,close⟩ := mem_iUnion₂.mp (show evaluate x ∈ ⋃ y ∈ D, ball y root by
      rw [covered]; trivial)
    exact mem_sUnion.mpr ⟨_,⟨y,center,rfl⟩,close⟩
  · rintro _ ⟨y,_,rfl⟩ ⟨a,b⟩ ⟨first,second⟩
    have pair : (evaluate a,evaluate b) ∈ diagonal := short ⟨y,symmetric first,second⟩
    exact mem_iInter.mpr fun i => inside i (mem_iInter.mp pair i)
abbrev CountableSmallCoverForRealTests := @problem_11_4_115 -- 246:45-51 countable_cover_nhds

private theorem countableDiscrete [MetricSpace X] [DiscreteTopology X]
    (finer : RealUniformity X ≤ (inferInstance : UniformSpace X)) : Countable X := by
  apply separableSpace_iff_countable.mp
  haveI : SecondCountableTopology X := by
    apply UniformSpace.secondCountable_of_almost_dense_set
    intro U member
    obtain ⟨family,countable,covered,small⟩ := problem_11_4_115
      (UniformSpace.le_def.mp finer member)
    let pieces := {A ∈ family | A.Nonempty}
    haveI : Countable pieces := (countable.mono (show pieces ⊆ family from fun _ h => h.1)).to_subtype
    have existsPoint (A : pieces) : ∃ x, x ∈ A.val := A.property.2
    choose point hit using existsPoint
    refine ⟨range point,countable_range _,eq_univ_of_forall ?_⟩
    intro x
    obtain ⟨A,inFamily,inside⟩ := mem_sUnion.mp (show x ∈ ⋃₀ family by rw [covered]; trivial)
    let i : pieces := ⟨A,inFamily,x,inside⟩
    exact mem_iUnion₂.mpr ⟨point i,mem_range_self i,small _ inFamily ⟨hit i,inside⟩⟩
  infer_instance

theorem problem_11_4_116_a [MetricSpace X] [DiscreteTopology X] [Uncountable X] :
    ¬ RealUniformity X ≤ (inferInstance : UniformSpace X) :=
  fun finer => not_countable_iff.mpr (inferInstance : Uncountable X) (countableDiscrete finer)
abbrev UncountableDiscreteRealTestsCannotDominateMetric := @problem_11_4_116_a -- 246:52-55

theorem problem_11_4_116_b [t : TopologicalSpace X] [DiscreteTopology X] [Uncountable X] :
    ¬ SemimetrizableUniformity (RealUniformity X) := by
  rintro ⟨d,same⟩
  haveI : @T0Space X (RealUniformity X).toTopologicalSpace := by
    rw [example_11_4_4_b]; infer_instance
  obtain ⟨metric,equal⟩ := (@p239_l45 X (RealUniformity X) _).mpr
    ((p247_l43 _).mp ⟨d,same⟩)
  have topology : metric.toUniformSpace.toTopologicalSpace = t :=
    (congrArg (fun u : UniformSpace X => u.toTopologicalSpace) equal).trans example_11_4_4_b
  have discrete : @DiscreteTopology X metric.toUniformSpace.toTopologicalSpace := by
    rw [topology]; infer_instance
  apply @problem_11_4_116_a X metric discrete _
  rw [topology]
  exact equal.ge
abbrev UncountableDiscreteRealTestsNotSemimetrizable := @problem_11_4_116_b -- 246:52-55

theorem problem_11_4_117_a [TopologicalSpace X] [DiscreteTopology X] :
    RealUniformity X = ⊥ ↔ Countable X := by
  constructor
  · intro same
    by_contra uncountable
    haveI := not_countable_iff.mp uncountable
    have countable : CountableUniformBase (RealUniformity X) := by
      rw [same]
      change IsCountablyGenerated (𝓟 (diagonal X))
      infer_instance
    exact problem_11_4_116_b ((@p247_l43 X (RealUniformity X) (RealUniformity X)).mpr countable)
  · intro countable
    obtain ⟨label,injective⟩ := Countable.exists_injective_nat X
    let f : C(X,ℝ) := ⟨fun x => label x,continuous_of_discreteTopology⟩
    apply uniformSpace_eq_bot.mpr
    apply mem_of_superset ((@problem_11_2_5 X ℝ (RealUniformity X) _ f).mp (realTestUniform f) _
      (Metric.uniformity_basis_dist.mem_of_mem one_pos))
    rintro ⟨x,y⟩ close
    change x = y
    apply injective
    by_contra unequal
    exact (Nat.pairwise_one_le_dist unequal).not_gt close
abbrev RealTestsDiscreteExactlyForCountableCarriers := @problem_11_4_117_a -- 246:56-60
theorem problem_11_4_117_b [TopologicalSpace X] [DiscreteTopology X] [Uncountable X] :
    ⊥ < RealUniformity X :=
  bot_lt_iff_ne_bot.mpr (mt problem_11_4_117_a.mp (not_countable_iff.mpr inferInstance))
abbrev UncountableRealTestsStrictlyCoarserThanDiscrete := @problem_11_4_117_b -- 246:58-60

theorem problem_11_4_121 :
    ∃ u : UniformSpace (ℝ × ℝ), @T2Space _ u.toTopologicalSpace ∧
      ¬ @NormalSpace _ u.toTopologicalSpace := by
  letI : TopologicalSpace ℝ := Chapter02.RightHalfOpenTopology
  haveI := Chapter06.example_6_7_3_a.1
  obtain ⟨u,same⟩ := theorem_11_4_5 (X := ℝ × ℝ)
  exact ⟨u,by rw [same]; infer_instance,by rw [same]; exact Chapter06.example_6_7_3_c⟩
abbrev SeparatedUniformSorgenfreyPlaneNotNormal := problem_11_4_121 -- 247:11-12

theorem problem_11_4_125 [u : UniformSpace X] : ∃ v : UniformSpace X,
    EquivalentUniformities u v ∧ @TotallyBounded X v univ := by
  let quotient := (SeparationQuotient.mk : X → SeparationQuotient X)
  haveI : T35Space (SeparationQuotient X) :=
    @T35Space.mk _ _ inferInstance (theorem_11_5_2 (X := SeparationQuotient X))
  have total := example_11_4_2_total (X := SeparationQuotient X)
  have compatible := example_11_4_2_topology (X := SeparationQuotient X)
  let beta := BetaUniformity (SeparationQuotient X)
  have induced := @IsUniformInducing.mk X (SeparationQuotient X) (beta.comap quotient)
    beta quotient rfl
  refine ⟨beta.comap quotient,?_,@totallyBounded_preimage X (SeparationQuotient X)
    (beta.comap quotient) beta quotient univ induced total⟩
  unfold EquivalentUniformities p223_l47 beta
  rw [UniformSpace.toTopologicalSpace_comap,compatible]
  exact SeparationQuotient.isInducing_mk.eq_induced
abbrev CompatiblePrecompactUniformityViaSeparatedQuotient := @problem_11_4_125 -- 247:25-26

def problem_11_4_202_def [u : UniformSpace X] {Y : Type*} (q : X → Y) :=
  ⨅ v : {v : UniformSpace Y // UniformContinuous[u,v] q}, v.val
abbrev FinalUniformity := @problem_11_4_202_def -- 247:29

theorem problem_11_4_202 [u : UniformSpace X] {Y Z : Type*} [w : UniformSpace Z]
    (q : X → Y) (g : Y → Z) :
    UniformContinuous[u,FinalUniformity q] q ∧
      (UniformContinuous[FinalUniformity q,w] g ↔ UniformContinuous (g ∘ q)) := by
  have projection : UniformContinuous[u,FinalUniformity q] q :=
    uniformContinuous_iInf_rng.mpr fun v => v.property
  refine ⟨projection,fun uniform =>
    @UniformContinuous.comp X Y Z u (FinalUniformity q) w g q uniform projection,fun composite => ?_⟩
  exact uniformContinuous_iff_le_comap.mpr
    (iInf_le (fun v : {v : UniformSpace Y // UniformContinuous[u,v] q} => v.val)
      ⟨w.comap g,uniformContinuous_comap' composite⟩)
abbrev QuotientUniformUniversalProperty := @problem_11_4_202 -- 247:29 uniformContinuous_iInf_rng

theorem problem_11_4_202_separated [UniformSpace X] {Y : Type*} [UniformSpace Y] {f : X → Y}
    (respects : ∀ x y, Inseparable x y → f x = f y) :
    UniformContinuous (SeparationQuotient.mk : X → SeparationQuotient X) ∧
      (UniformContinuous (SeparationQuotient.lift f respects) ↔ UniformContinuous f) :=
  ⟨SeparationQuotient.uniformContinuous_mk,SeparationQuotient.uniformContinuous_lift respects⟩
abbrev SeparatedQuotientUniformUniversalProperty := @problem_11_4_202_separated -- 247:29 SeparationQuotient.uniformContinuous_lift
end Wilansky.TopologyForAnalysis.Chapter11
