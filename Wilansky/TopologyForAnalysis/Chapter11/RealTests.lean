import Wilansky.TopologyForAnalysis.Chapter11.Completion
import Wilansky.TopologyForAnalysis.Chapter08.RealPowers
import Wilansky.TopologyForAnalysis.Chapter08.Remainders
import Wilansky.TopologyForAnalysis.Chapter08.FiniteTests
import Wilansky.TopologyForAnalysis.Chapter08.SeparationTests

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace TopologicalSpace Chapter04 Chapter08
open scoped Uniformity
universe u
variable {X : Type u}

section
variable [t : TopologicalSpace X]

def example_11_4_2_beta (X : Type*) [TopologicalSpace X] := WeakUniformity (eta (X := X))
abbrev BetaUniformity := example_11_4_2_beta -- 242:33-38
theorem betaInducing : @IsUniformInducing X (Beta X) (BetaUniformity X) _ eta :=
  @IsUniformInducing.mk X (Beta X) (BetaUniformity X) _ eta rfl
theorem example_11_4_2_total : @TotallyBounded X (BetaUniformity X) univ :=
  letI := BetaUniformity X
  totallyBounded_preimage betaInducing isCompact_univ.totallyBounded
abbrev BetaAlwaysPrecompact := @example_11_4_2_total -- 242:38-40 totallyBounded_preimage
theorem example_11_4_2_topology [T35Space X] : (BetaUniformity X).toTopologicalSpace = t :=
  etaEmbedding.eq_induced.symm
abbrev BetaCompatible := @example_11_4_2_topology -- 242:50-51
theorem example_11_4_2_complete [T35Space X] : @CompleteSpace X (BetaUniformity X) ↔ CompactSpace X := by
  have criterion := @theorem_11_3_7 X (BetaUniformity X)
  rw [example_11_4_2_topology,and_iff_right example_11_4_2_total] at criterion
  exact criterion.symm
abbrev BetaCompleteExactlyForCompactSpaces := @example_11_4_2_complete -- 242:40-41
theorem example_11_5_1 [T35Space X] :
    @SeparatedCompletion X (Beta X) (BetaUniformity X) _ eta :=
  ⟨⟨inferInstance,isUniformEmbedding_comap etaEmbedding.injective,etaDense⟩,inferInstance⟩
abbrev BetaAsSeparatedCompletion := @example_11_5_1 -- 253:38-254:7 isUniformEmbedding_comap
theorem example_11_5_1_extension [T35Space X] : CStarEmbedded (eta (X := X)) := example_8_5_2_b
abbrev BoundedExtensionInBetaCompletion := @example_11_5_1_extension -- 253:44-46
theorem problem_11_4_111 [T35Space X] (f : C(X,ℝ)) :
    UniformContinuous[BetaUniformity X,inferInstance] f ↔ f ∈ BoundedContinuousFunctions X := by
  letI := BetaUniformity X
  constructor
  · intro uniform
    change BddAbove (range f) ∧ BddBelow (range f)
    simpa only [image_univ] using problem_11_3_9_b example_11_4_2_total uniform
  · intro bounded
    obtain ⟨F,agrees⟩ := problem_8_3_1 f bounded
    rw [← agrees]
    exact (CompactSpace.uniformContinuous_of_continuous F.continuous).comp betaInducing.uniformContinuous
abbrev BetaUniformRealExactlyBounded := @problem_11_4_111 -- 246:32-36

theorem problem_11_4_110 [T35Space X] :
    BetaUniformity X =
      WeakUniformFamily (Z := fun _ : BoundedContinuousFunctions X => ℝ) (fun f => (f.val : X → ℝ)) := by
  let tests := fun f : BoundedContinuousFunctions X => (f.val : X → ℝ)
  let v := WeakUniformFamily (Z := fun _ : BoundedContinuousFunctions X => ℝ) tests
  apply le_antisymm
  · exact (@problem_11_4_4 _ X (fun _ : BoundedContinuousFunctions X => ℝ) _
      (BetaUniformity X) tests).mpr fun f => (problem_11_4_111 _).mpr f.property
  · letI := v
    change v ≤ WeakUniformity (eta (X := X))
    apply (p241_l08 _).mp
    apply (isUniformInducing_val _).uniformContinuous_iff.mpr
    apply uniformContinuous_pi.mpr
    intro f
    apply (isUniformInducing_val _).uniformContinuous_iff.mpr
    let realTest : C(X,ℝ) := ⟨fun x => f x,continuous_subtype_val.comp f.continuous⟩
    have bounded : realTest ∈ BoundedContinuousFunctions X := by
      refine ⟨⟨1,?_⟩,⟨0,?_⟩⟩
      · rintro _ ⟨x,rfl⟩; exact (f x).property.2
      · rintro _ ⟨x,rfl⟩; exact (f x).property.1
    exact uniformContinuous_iff_le_comap.mpr (iInf_le
      (fun g : BoundedContinuousFunctions X => WeakUniformity (tests g)) ⟨realTest,bounded⟩)
abbrev BetaInitialForBoundedRealTests := @problem_11_4_110 -- 246:22-31 uniformContinuous_pi
theorem example_11_4_4_c [T35Space X] : RealUniformity X ≤ BetaUniformity X := by
  rw [problem_11_4_110]
  exact le_iInf fun f => iInf_le (fun g : C(X,ℝ) => WeakUniformity (g : X → ℝ)) f.val
abbrev RealUniformityFinerThanBeta := @example_11_4_4_c -- 244:7-8
theorem realTestUniform (f : C(X,ℝ)) : UniformContinuous[RealUniformity X,inferInstance] f :=
  uniformContinuous_iff_le_comap.mpr (iInf_le (fun g : C(X,ℝ) => WeakUniformity (g : X → ℝ)) f)
theorem example_11_4_4_d [T35Space X] : RealUniformity X = BetaUniformity X ↔ Pseudocompact X := by
  constructor
  · intro same f
    apply (problem_11_4_111 f).mp
    rw [← same]
    exact realTestUniform f
  · intro bounded
    exact le_antisymm example_11_4_4_c (le_iInf fun f =>
      uniformContinuous_iff_le_comap.mp ((problem_11_4_111 f).mpr (bounded f)))
abbrev RealTestsAgreeWithBetaIffPseudocompact := @example_11_4_4_d -- 244:8-10
theorem example_11_4_4_e [T35Space X] (failure : ¬ Pseudocompact X) :
    ∃ u v : UniformSpace X, u.toTopologicalSpace = t ∧ v.toTopologicalSpace = t ∧ u ≠ v :=
  ⟨RealUniformity X,BetaUniformity X,example_11_4_4_b,example_11_4_2_topology,
    mt example_11_4_4_d.mp failure⟩
abbrev NonpseudocompactSpacesHaveSeveralUniformities := @example_11_4_4_e -- 244:10-11

theorem realInducing :
    @IsUniformInducing X (C(X,ℝ) → ℝ) (RealUniformity X) _ RealEvaluation := by
  letI := RealUniformity X
  apply isUniformInducing_iff_uniformSpace.mpr
  rw [Pi.uniformSpace_eq,UniformSpace.comap_iInf]
  simp only [← UniformSpace.comap_comap]
  rfl
theorem example_11_4_5 [T35Space X] : @CompleteSpace X (RealUniformity X) ↔ Realcompact X := by
  rw [problem_8_6_122]
  constructor
  · intro complete
    letI := RealUniformity X
    have closed := (completeSpace_iff_isComplete_range realInducing).mp complete
    exact ⟨C(X,ℝ),RealEvaluation,problem_8_6_122_embedding,closed.isClosed⟩
  · rintro ⟨A,e,closed⟩
    let v := WeakUniformity e
    haveI : @CompleteSpace X v := (completeSpace_iff_isComplete_range
      (show @IsUniformInducing X (A → ℝ) v _ e from ⟨rfl⟩)).mpr closed.isClosed_range.isComplete
    have uniform : UniformContinuous[RealUniformity X,inferInstance] e := by
      letI := RealUniformity X
      apply uniformContinuous_pi.mpr
      intro i
      exact realTestUniform ⟨fun x => e x i,(continuous_apply i).comp closed.continuous⟩
    exact corollary_11_3_1_a (u := v) (uniformContinuous_iff_le_comap.mp uniform)
      (closed.isEmbedding.eq_induced.symm.trans example_11_4_4_b.symm)
abbrev RealUniformCompletenessIffRealcompact := @example_11_4_5 -- 244:16-29 completeSpace_iff_isComplete_range

theorem problem_11_5_103 [T35Space X] :
    @SeparatedCompletion X (↥(Upsilon X)) (RealUniformity X) (RealUniformity (↥(Upsilon X))) upsilonMap := by
  have compatible := example_11_4_4_b (X := ↥(Upsilon X))
  have inducing : @IsUniformInducing X (↥(Upsilon X)) (RealUniformity X)
      (RealUniformity (↥(Upsilon X))) upsilonMap := by
    apply (@isUniformInducing_iff_uniformSpace X (↥(Upsilon X)) (RealUniformity X)
      (RealUniformity (↥(Upsilon X))) upsilonMap).mpr
    unfold RealUniformity example_11_4_4_a WeakUniformFamily p241_l14 WeakUniformity p240_l51
    rw [UniformSpace.comap_iInf]
    simp only [← UniformSpace.comap_comap]
    apply le_antisymm
    · apply le_iInf
      intro f
      obtain ⟨F,agrees⟩ := upsilonExtends f
      exact (iInf_le (fun g : C(↥(Upsilon X),ℝ) => WeakUniformity (g ∘ upsilonMap)) F).trans_eq
        (congrArg (fun h : X → ℝ => WeakUniformity h) agrees)
    · exact le_iInf fun F => iInf_le (fun g : C(X,ℝ) => WeakUniformity (g : X → ℝ))
        ⟨F ∘ upsilonMap,F.continuous.comp upsilonContinuous⟩
  refine ⟨⟨example_11_4_5.mpr theorem_8_6_1,
    @IsUniformEmbedding.mk X (↥(Upsilon X)) (RealUniformity X) (RealUniformity (↥(Upsilon X)))
      upsilonMap inducing upsilonEmbedding.injective,?_⟩,?_⟩
  · rw [compatible]; exact upsilonDense
  · rw [compatible]; infer_instance
abbrev UpsilonAsRealTestCompletion := @problem_11_5_103 -- 255:16 UniformSpace.comap_iInf
theorem problem_11_5_109 [T35Space X] (A : Set X) :
    Pseudobounded A ↔ @TotallyBounded X (RealUniformity X) A := by
  letI := RealUniformity X
  constructor
  · intro bounded
    apply (totallyBounded_image_iff realInducing).mp
    let boxes := fun f : C(X,ℝ) => closure (f '' A)
    have compact (f : C(X,ℝ)) : IsCompact (boxes f) :=
      (isBounded_iff_bddBelow_bddAbove.mpr (And.symm (bounded f))).isCompact_closure
    apply (isCompact_univ_pi compact).totallyBounded.subset
    rintro _ ⟨x,member,rfl⟩ f _
    exact subset_closure (mem_image_of_mem _ member)
  · exact fun bounded f => problem_11_3_9_b bounded (realTestUniform f)
abbrev RealPrecompactnessIffPseudobounded := @problem_11_5_109 -- 255:39-44 isCompact_univ_pi
theorem problem_11_5_112 [T35Space X] :
    NSSpace X ↔ @NeumannComplete X (RealUniformity X) := by
  unfold NSSpace problem_8_6_115_def NeumannComplete problem_11_5_110_def
  rw [and_iff_right (inferInstance : T35Space X),example_11_4_4_b]
  simp only [← problem_11_5_109]
abbrev RealNeumannCompletenessIffNS := @problem_11_5_112 -- 255:54-58

theorem example_11_4_3_sequential [T4Space X] : @SequentialCompleteness X (BetaUniformity X) := by
  letI := BetaUniformity X
  intro x cauchy
  have mapped : CauchySeq (eta ∘ x) := by
    unfold CauchySeq
    rw [← Filter.map_map]
    exact Cauchy.map cauchy betaInducing.uniformContinuous
  obtain ⟨z,limit⟩ := cauchySeq_tendsto_of_complete mapped
  have inside : z ∈ range eta := by
    by_contra outside
    exact theorem_8_3_2_b outside x limit
  obtain ⟨a,rfl⟩ := inside
  refine ⟨a,?_⟩
  rw [example_11_4_2_topology,etaEmbedding.toIsInducing.nhds_eq_comap]
  exact tendsto_comap_iff.mpr limit
abbrev BetaSequentiallyCompleteForNormalHausdorff := @example_11_4_3_sequential -- 243:3-9
theorem example_11_4_3_nonmetric [T35Space X] (failure : ¬ CompactSpace X) :
    ¬ SemimetrizableUniformity (BetaUniformity X) := by
  rintro ⟨d,same⟩
  haveI : PseudoMetrizableSpace X := by
    have metric := @p247_l46_a X (BetaUniformity X) ⟨d,same⟩
    rw [example_11_4_2_topology] at metric
    exact metric
  haveI : T4Space X := by
    letI := metrizableSpaceMetric X
    infer_instance
  apply failure
  apply example_11_4_2_complete.mp
  have sequential := example_11_4_3_sequential (X := X)
  rw [← same] at sequential ⊢
  exact (@problem_11_3_1_b X d).mpr sequential
abbrev NoncompactBetaUniformityNotSemimetrizable := @example_11_4_3_nonmetric -- 243:10-13
theorem p243_l14 [T35Space X] (failure : ¬ CompactSpace X) :
    ∃ u : UniformSpace X, u.toTopologicalSpace = t ∧ ¬ SemimetrizableUniformity u :=
  ⟨BetaUniformity X,example_11_4_2_topology,example_11_4_3_nonmetric failure⟩
abbrev NoncompactTychonoffNonmetricUniformization := @p243_l14 -- 243:14-15

theorem p243_l17 {M : Type*} [metric : MetricSpace M] (failure : ¬ CompactSpace M) :
    ∃ u : UniformSpace M, EquivalentUniformities u metric.toUniformSpace ∧
      ¬ SemimetrizableUniformity u ∧ SemimetrizableUniformity metric.toUniformSpace := by
  obtain ⟨u,same,nonmetric⟩ := p243_l14 failure
  exact ⟨u,same,nonmetric,metric.toPseudoMetricSpace,rfl⟩
abbrev NoncompactMetricSpaceHasBothKinds := @p243_l17 -- 243:16-19
theorem problem_11_4_3 [Infinite X] [DiscreteTopology X] :
    ∃ u : UniformSpace X, u.toTopologicalSpace = t ∧ ¬ SemimetrizableUniformity u := by
  refine ⟨BetaUniformity X,example_11_4_2_topology,example_11_4_3_nonmetric ?_⟩
  intro compact
  exact (Set.infinite_univ (α := X)) isCompact_univ.finite_of_discrete
abbrev InfiniteDiscreteHasNonmetricUniformity := @problem_11_4_3 -- 244:37-38 IsCompact.finite
theorem problem_11_5_111 :
    ∃ u : UniformSpace ℕ, @FirstCountableTopology ℕ u.toTopologicalSpace ∧
      @SequentialCompleteness ℕ u ∧ ¬ @NeumannComplete ℕ u ∧ ¬ @CompleteSpace ℕ u := by
  have failure : ¬ CompactSpace ℕ := fun _ =>
    (Set.infinite_univ (α := ℕ)) isCompact_univ.finite_of_discrete
  refine ⟨BetaUniformity ℕ,by rw [example_11_4_2_topology]; infer_instance,
    example_11_4_3_sequential,?_,mt example_11_4_2_complete.mp failure⟩
  intro neumann
  have compact := neumann univ (@isClosed_univ ℕ (BetaUniformity ℕ).toTopologicalSpace)
    example_11_4_2_total
  rw [example_11_4_2_topology] at compact
  exact failure (isCompact_univ_iff.mp compact)
abbrev FirstCountableSequentialCompletenessNotNeumann := problem_11_5_111 -- 255:52-53
end

theorem problem_11_4_2_a :
    CompressedDistance.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace ℝ) ∧
      ¬ @CompleteSpace ℝ CompressedDistance.toUniformSpace :=
  ⟨example_11_1_2_topology,example_11_3_1.2.1⟩
abbrev IncompleteRealMetricModel := problem_11_4_2_a -- 244:34-35
theorem problem_11_4_2_b : CompleteSpace ℝ := inferInstance
abbrev CompleteEuclideanModel := problem_11_4_2_b -- 244:35 =CompleteSpace
theorem problem_11_4_2_c : (BetaUniformity ℝ).toTopologicalSpace = (inferInstance : TopologicalSpace ℝ) ∧
    @SequentialCompleteness ℝ (BetaUniformity ℝ) ∧ ¬ @CompleteSpace ℝ (BetaUniformity ℝ) :=
  ⟨example_11_4_2_topology,example_11_4_3_sequential,
    mt example_11_4_2_complete.mp (fun _ => Chapter09.problem_9_1_103_note_counterexample.2.2.2
      isCompact_univ.isBounded)⟩
abbrev SequentiallyCompleteIncompleteRealModel := problem_11_4_2_c -- 244:36
theorem p242_l16 : (RealUniformity ℚ).toTopologicalSpace = (inferInstance : TopologicalSpace ℚ) ∧
    @CompleteSpace ℚ (RealUniformity ℚ) :=
  ⟨example_11_4_4_b,example_11_4_5.mpr theorem_8_6_3⟩
abbrev CompleteUniformityOnRationals := p242_l16 -- 242:16-18
theorem problem_11_4_102_a [PseudoMetricSpace X] (uniform : ∀ f : C(X,ℝ), UniformContinuous f) :
    CompleteSpace X := Chapter09.problem_9_1_114 (problem_4_3_203.mp uniform)
abbrev AllContinuousRealTestsUniformForceMetricCompleteness := @problem_11_4_102_a -- 245:47-50
theorem problem_11_4_102_b :
    ∃ (A : Type) (u : UniformSpace A), ¬ @CompleteSpace A u ∧
      ∀ f : A → ℝ, Continuous[u.toTopologicalSpace,inferInstance] f →
        UniformContinuous[u,inferInstance] f := by
  refine ⟨_,_,mt example_11_4_5.mp p181_l21.2,fun f regular => ?_⟩
  rw [example_11_4_4_b] at regular
  exact realTestUniform ⟨f,regular⟩
abbrev IncompleteUniformCountermodel := problem_11_4_102_b -- 245:51-52
end Wilansky.TopologyForAnalysis.Chapter11
