import Wilansky.TopologyForAnalysis.Chapter11.RealTests
import Wilansky.TopologyForAnalysis.Chapter08.OnePoint
import Wilansky.TopologyForAnalysis.Chapter08.NaturalRemainder
import Wilansky.TopologyForAnalysis.Chapter08.Retracts
import Wilansky.TopologyForAnalysis.Chapter09.Category

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology TopologicalSpace UniformSpace Chapter08
open scoped Uniformity OnePoint
variable {X : Type*}

local instance regularOnePoint [TopologicalSpace X] [LocallyCompactSpace X] [RegularSpace X] :
    RegularSpace (OnePoint X) :=
  theorem_8_1_2_regular.mpr inferInstance

section
variable [u : UniformSpace X]

theorem problem_11_5_104 [T0Space X] (small : TotallyBounded (univ : Set X)) :
    BetaUniformity X ≤ u := by
  haveI : T35Space X := @T35Space.mk X _ inferInstance theorem_11_5_2
  haveI : CompactSpace (Completion X) := (problem_11_5_1 (theorem_11_5_6_a (X := X)).1).mpr small
  obtain ⟨extension,agrees⟩ := lemma_8_3_2
    (⟨(↑),Completion.continuous_coe X⟩ : C(X,Completion X))
  change extension ∘ eta = ((↑) : X → Completion X) at agrees
  apply le_iff_uniformContinuous_id.mpr
  apply (@IsUniformInducing.uniformContinuous_iff X X (Completion X) (BetaUniformity X) u _
    id (↑) (Completion.isUniformInducing_coe X)).mpr
  rw [Function.comp_id,← agrees]
  exact @UniformContinuous.comp X (Beta X) (Completion X) (BetaUniformity X) _ _ extension eta
    (CompactSpace.uniformContinuous_of_continuous extension.continuous)
    (@uniformContinuous_comap X (Beta X) eta _)
abbrev BetaFinestCompatiblePrecompact := @problem_11_5_104 -- 255:17-23

theorem problem_11_4_106 (failure : ¬ TotallyBounded (univ : Set X)) :
    ¬ BetaUniformity X ≤ u := by
  intro finer
  apply failure
  simpa only [image_id] using @TotallyBounded.image X X (BetaUniformity X) u id univ
    example_11_4_2_total (le_iff_uniformContinuous_id.mp finer)
abbrev BetaDoesNotDominateNonprecompactStructures := @problem_11_4_106 -- 245:62

theorem problem_11_4_103_hint [T0Space X] [CompactSpace X] (S : Set X) :
    BetaUniformity S ≤ (inferInstance : UniformSpace S) :=
  problem_11_5_104 (problem_11_3_6.mpr (isCompact_univ.totallyBounded.subset (subset_univ S)))
abbrev BetaDominatesCompactSubspaceUniformity := @problem_11_4_103_hint -- 245:55-57

private theorem onePointUniform [LocallyCompactSpace X] :
    UniformContinuous[u,uniformSpaceOfCompactR1] ((↑) : X → OnePoint X) := by
  letI : UniformSpace (OnePoint X) := uniformSpaceOfCompactR1
  apply (problem_11_2_5 _).mpr
  intro U member
  obtain ⟨V,known,symmetric,small⟩ := comp_symm_of_uniformity member
  obtain ⟨K,⟨_,compact⟩,outside⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp
    (ball_mem_nhds (∞ : OnePoint X) known)
  let patch := fun x : X => ((↑) : X → OnePoint X) ⁻¹' ball (↑x) V
  have near (x : X) (_ : x ∈ K) : patch x ∈ 𝓝 x :=
    (OnePoint.continuous_coe.tendsto x) (ball_mem_nhds _ known)
  obtain ⟨W,large,cover⟩ := lebesgue_number_lemma_nhds compact near
  apply mem_of_superset (inter_mem large (symm_le_uniformity large))
  rintro ⟨x,y⟩ ⟨forward,reverse⟩
  by_cases hx : x ∈ K
  · obtain ⟨z,inside⟩ := cover x hx
    exact small ⟨↑z,symmetric (inside (refl_mem_uniformity large)),inside forward⟩
  by_cases hy : y ∈ K
  · obtain ⟨z,inside⟩ := cover y hy
    exact small ⟨↑z,symmetric (inside reverse),inside (refl_mem_uniformity large)⟩
  exact small ⟨∞,symmetric (outside (.inl ⟨x,hx,rfl⟩)),outside (.inl ⟨y,hy,rfl⟩)⟩
end

section
variable [t : TopologicalSpace X] [LocallyCompactSpace X] [RegularSpace X]

def example_11_4_2_alpha (X : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [RegularSpace X] :=
  UniformSpace.comap ((↑) : X → OnePoint X) uniformSpaceOfCompactR1
abbrev AlphaUniformity := example_11_4_2_alpha -- 242:42-45 uniformSpaceOfCompactR1

theorem example_11_4_2_alphaTopology : (AlphaUniformity X).toTopologicalSpace = t :=
  OnePoint.isOpenEmbedding_coe.isEmbedding.eq_induced.symm
abbrev AlphaCompatible := @example_11_4_2_alphaTopology -- 242:50-51
theorem example_11_4_2_alphaTotal : @TotallyBounded X (AlphaUniformity X) univ := by
  letI : UniformSpace (OnePoint X) := uniformSpaceOfCompactR1
  letI := AlphaUniformity X
  have induced : @IsUniformInducing X (OnePoint X) (AlphaUniformity X) _ (↑) := ⟨rfl⟩
  exact totallyBounded_preimage induced isCompact_univ.totallyBounded
abbrev AlphaPrecompact := @example_11_4_2_alphaTotal -- 242:42-46

theorem problem_11_5_106_b (u : UniformSpace X) (same : u.toTopologicalSpace = t) :
    u ≤ AlphaUniformity X := by
  subst t
  letI := u
  exact uniformContinuous_iff_le_comap.mp (onePointUniform (X := X))
abbrev AlphaCoarsestEvenWithoutPrecompactness := @problem_11_5_106_b -- 255:30-31
theorem problem_11_5_105 (u : UniformSpace X) (same : u.toTopologicalSpace = t)
    (_small : @TotallyBounded X u univ) : u ≤ AlphaUniformity X :=
  problem_11_5_106_b u same
abbrev AlphaCoarsestCompatiblePrecompact := @problem_11_5_105 -- 255:24-28

theorem example_11_4_2_order [T2Space X] : BetaUniformity X ≤ AlphaUniformity X := by
  haveI : T35Space X := @T35Space.mk X t inferInstance p157_l11.2
  exact problem_11_5_106_b _ example_11_4_2_topology
abbrev BetaDominatesAlpha := @example_11_4_2_order -- 242:46-49
theorem example_11_4_2_compact [T2Space X] [CompactSpace X] : BetaUniformity X = AlphaUniformity X :=
  (theorem_11_4_6 (X := X)).unique example_11_4_2_topology example_11_4_2_alphaTopology
abbrev CompactAlphaEqualsBeta := @example_11_4_2_compact -- 242:49

theorem uniqueAtOnePoint [T2Space X] (bounded : Chapter04.Pseudocompact X)
    (same : EquivalentOver (eta (X := X)) ((↑) : X → OnePoint X)) :
    ∃! u : UniformSpace X, u.toTopologicalSpace = t := by
  obtain ⟨h,agrees⟩ := same
  letI : UniformSpace (OnePoint X) := uniformSpaceOfCompactR1
  have reverse : AlphaUniformity X ≤ BetaUniformity X := by
    apply (@uniformContinuous_iff_le_comap X (Beta X) (AlphaUniformity X) _ eta).mp
    have composition : h.symm ∘ ((↑) : X → OnePoint X) = eta := by
      funext x
      exact h.symm_apply_eq.mpr (congrFun agrees x).symm
    rw [← composition]
    exact @UniformContinuous.comp X (OnePoint X) (Beta X) (AlphaUniformity X) _ _ h.symm (↑)
      (CompactSpace.uniformContinuous_of_continuous h.symm.continuous)
      (@uniformContinuous_comap X (OnePoint X) (↑) _)
  refine ⟨AlphaUniformity X,example_11_4_2_alphaTopology,fun v compatible => ?_⟩
  apply le_antisymm (problem_11_5_106_b _ compatible)
  apply reverse.trans
  subst t
  letI := v
  exact problem_11_5_104 (problem_11_3_22_a bounded)

theorem problem_11_5_108 [T2Space X] [CountablyCompactSpace X] [NoncompactSpace X]
    (same : EquivalentOver (eta (X := X)) ((↑) : X → OnePoint X)) :
    ∃! u : UniformSpace X, u.toTopologicalSpace = t :=
  uniqueAtOnePoint Chapter07.problem_7_1_114 same
abbrev OnePointBetaForcesUniqueCountablyCompactUniformity := @problem_11_5_108 -- 255:34-38
end

theorem problem_11_4_103 {S : Set ℝ} (bounded : Bornology.IsBounded S) :
    BetaUniformity S ≤ (inferInstance : UniformSpace S) :=
  problem_11_5_104 (problem_11_3_6.mpr (Chapter09.problem_9_1_103_real _ bounded))
abbrev BetaDominatesBoundedRealSubspace := @problem_11_4_103 -- 245:53-55
theorem problem_11_4_105 {S : Set ℝ} (unbounded : ¬ Bornology.IsBounded S) :
    ¬ BetaUniformity S ≤ (inferInstance : UniformSpace S) :=
  problem_11_4_106 fun small => unbounded (problem_11_3_6.mp small).isBounded
abbrev BetaDoesNotDominateUnboundedRealSubspace := @problem_11_4_105 -- 245:60-61

theorem problem_11_4_104 : (inferInstance : UniformSpace ℕ) < BetaUniformity ℕ := by
  have noncompact : ¬ CompactSpace ℕ :=
    fun _ => (Set.infinite_univ (α := ℕ)) isCompact_univ.finite_of_discrete
  refine lt_of_le_of_ne bot_le fun same => ?_
  exact example_11_4_3_nonmetric noncompact ⟨inferInstance,same⟩
abbrev NaturalUniformityStrictlyFinerThanBeta := problem_11_4_104 -- 245:58-59
theorem problem_11_5_106_a : ¬ BetaUniformity ℕ ≤ (inferInstance : UniformSpace ℕ) :=
  problem_11_4_104.not_ge
abbrev BetaMaximalityRequiresPrecompactness := problem_11_5_106_a -- 255:29-30
theorem problem_11_4_108 :
    ∃ u v : UniformSpace ℕ, EquivalentUniformities u v ∧ u ≠ v ∧
      ∀ f : C(ℕ,ℝ), f ∈ Chapter04.BoundedContinuousFunctions ℕ →
        UniformContinuous[u,inferInstance] f ∧ UniformContinuous[v,inferInstance] f :=
  ⟨inferInstance,BetaUniformity ℕ,example_11_4_2_topology.symm,problem_11_4_104.ne,
    fun f bounded => ⟨uniformContinuous_iff_le_comap.mpr bot_le,(problem_11_4_111 f).mpr bounded⟩⟩
abbrev TwoNaturalUniformitiesPassBoundedTests := problem_11_4_108 -- 246:16-18
theorem problem_11_4_109 [t : TopologicalSpace X] [T35Space X] (failure : ¬ CompactSpace X) :
    ¬ SemimetrizableUniformity (BetaUniformity X) := by
  rintro ⟨d,same⟩
  have topology : d.toUniformSpace.toTopologicalSpace = t :=
    (congrArg (fun u : UniformSpace X => u.toTopologicalSpace) same).trans example_11_4_2_topology
  have boundedTests : ∀ f : @ContinuousMap X ℝ t inferInstance,
      f ∈ Chapter04.BoundedContinuousFunctions X → UniformContinuous[d.toUniformSpace,inferInstance] f :=
    fun f bounded => by rw [same]; exact (problem_11_4_111 f).mpr bounded
  apply failure
  apply example_11_4_2_complete.mp
  rw [← same]
  letI := d
  apply Chapter09.problem_9_1_114
  apply problem_8_5_116_bounded
  rw [topology]
  exact boundedTests
abbrev BetaNonmetricOnNoncompactSpaces := @problem_11_4_109 -- 246:19-21
theorem problem_11_4_114 : RealUniformity ℕ = (inferInstance : UniformSpace ℕ) ∧
    (inferInstance : UniformSpace ℕ) = ⊥ := by
  refine ⟨le_antisymm ?_ bot_le,rfl⟩
  rw [← Nat.isUniformEmbedding_coe_real.toIsUniformInducing.comap_uniformSpace]
  exact uniformContinuous_iff_le_comap.mp
    (realTestUniform (⟨(↑),continuous_of_discreteTopology⟩ : C(ℕ,ℝ)))
abbrev NaturalRealTestsRecoverDiscreteUniformity := problem_11_4_114 -- 246:41-44
theorem problem_11_4_118 :
    @CompleteSpace ℚ (RealUniformity ℚ) ∧
      @IsMeagre ℚ (RealUniformity ℚ).toTopologicalSpace univ :=
  ⟨p242_l16.2,by rw [p242_l16.1]; exact Chapter09.rationalSmall⟩
abbrev FirstCategoryCompleteUniformSpace := problem_11_4_118 -- 246:61-65
theorem problem_11_4_120 :
    let tests := {f : C(ℕ,ℝ) | UniformContinuous f ∧ f ∈ Chapter04.BoundedContinuousFunctions ℕ}
    (inferInstance : UniformSpace ℕ) ≠ WeakUniformFamily (Z := fun _ : tests => ℝ)
      (fun f => (f.val : ℕ → ℝ)) := by
  intro tests
  have same : tests = Chapter04.BoundedContinuousFunctions ℕ := by
    ext f
    exact ⟨And.right,fun bounded => ⟨uniformContinuous_iff_le_comap.mpr bot_le,bounded⟩⟩
  rw [same,← problem_11_4_110]
  exact problem_11_4_104.ne
abbrev BoundedUniformTestsNeedNotGenerate := problem_11_4_120 -- 247:7-10
end Wilansky.TopologyForAnalysis.Chapter11
