import Wilansky.TopologyForAnalysis.Chapter12.VectorSpaces
import Wilansky.TopologyForAnalysis.Chapter08.Hemicompact
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Topology TopologicalSpace Filter Metric

section Seminormed
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

theorem lemma_12_4_1 {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] (f : V →ₗ[ℝ] ℝ) :
    Continuous f ↔ ∃ U ∈ 𝓝 (0 : V), ∃ M : ℝ, ∀ x ∈ U, |f x| ≤ M := by
  constructor
  · intro regular
    exact ⟨f ⁻¹' Ioo (-1) 1,regular.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by simp) (by simp)),1,fun _ hit => (abs_lt.mpr hit).le⟩
  rintro ⟨U,near,M,bound⟩
  apply continuous_of_continuousAt_zero f
  rw [ContinuousAt,map_zero,Metric.tendsto_nhds]
  intro ε positive
  have nonneg : 0 ≤ M := (abs_nonneg _).trans (bound 0 (mem_of_mem_nhds near))
  obtain ⟨c,pos,small⟩ := exists_between (show 0 < ε / (M+1) by positivity)
  have shifted : (fun x : V => c⁻¹ • x) ⁻¹' U ∈ 𝓝 (0 : V) :=
    (continuous_const.smul continuous_id).continuousAt.preimage_mem_nhds (by simpa)
  filter_upwards [shifted] with x member
  rw [Real.dist_eq,sub_zero,show f x = c * f (c⁻¹ • x) by
    rw [map_smul,smul_eq_mul,mul_inv_cancel_left₀ pos.ne'],abs_mul,abs_of_pos pos]
  exact (mul_le_mul_of_nonneg_left (bound _ member) pos.le).trans_lt
    (by linarith [(lt_div_iff₀ (show 0 < M+1 by positivity)).mp small])
abbrev LocalBoundCharacterizesContinuousForms := @lemma_12_4_1 -- 289:3-12

def p289_l15 (f : E → ℝ) := ⨆ x : closedBall (0 : E) 1, ‖f x‖ₑ
abbrev ExtendedFunctionalSize := @p289_l15 -- 289:14-16
theorem example_12_4_4 (f : E →ₗ[ℝ] ℝ) :
    Continuous f ↔ ∃ M : ℝ, ∀ x ∈ closedBall (0 : E) 1, |f x| ≤ M := by
  constructor
  · intro regular
    let g : E →L[ℝ] ℝ := ⟨f,regular⟩
    refine ⟨‖g‖,fun x member => ?_⟩
    have small : ‖x‖ ≤ 1 := by simpa using mem_closedBall.mp member
    simpa [Real.norm_eq_abs,g] using (g.le_opNorm x).trans
      (mul_le_of_le_one_right (norm_nonneg _) small)
  exact fun bounded => (lemma_12_4_1 f).mpr ⟨_,closedBall_mem_nhds _ zero_lt_one,bounded⟩
abbrev DiscBoundCharacterizesContinuity := @example_12_4_4 -- 289:13-21
theorem p289_l21 (f : StrongDual ℝ E) (x : E) : |f x| ≤ ‖f‖ * ‖x‖ := by
  simpa [Real.norm_eq_abs] using f.le_opNorm x
abbrev FunctionalEvaluationEstimate := @p289_l21 -- 289:21-26 ContinuousLinearMap.le_opNorm
theorem theorem_12_4_1 (S : Submodule ℝ E) (f : StrongDual ℝ S) :
    ∃ g : StrongDual ℝ E, (∀ x : S, g x = f x) ∧ ‖g‖ = ‖f‖ :=
  exists_extension_norm_eq S f
abbrev RealHahnBanachExtension := @theorem_12_4_1 -- 289:41-290:26 exists_extension_norm_eq
theorem corollary_12_4_1 (x : E) (positive : ‖x‖ ≠ 0) :
    ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ f x = ‖x‖ := exists_dual_vector ℝ x positive
abbrev NormAttainedByUnitFunctional := @corollary_12_4_1 -- 290:27-34 exists_dual_vector

theorem problem_12_4_13 (S : Submodule ℝ E) (closed : IsClosed (S : Set E))
    {x : E} (outside : x ∉ S) :
    ∃ f : StrongDual ℝ E, (∀ y ∈ S, f y = 0) ∧ f x = 1 := by
  obtain ⟨g,c,bound,strict⟩ := geometric_hahn_banach_closed_point S.convex closed outside
  have pos : 0 < c := by simpa using bound 0 S.zero_mem
  refine ⟨(g x)⁻¹ • g,fun y member => ?_,by simp [(pos.trans strict).ne']⟩
  have vanishes : g y = 0 := by
    by_contra nonzero
    have impossible := bound _ (S.smul_mem (c / g y) member)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ nonzero] at impossible
    exact lt_irrefl _ impossible
  simp [vanishes]
abbrev NormalizedSubspaceSeparator := @problem_12_4_13 -- 294:27-32 geometric_hahn_banach_closed_point
theorem problem_12_4_15 (S : Submodule ℝ E) :
    IsClosed (S : Set E) ↔ IsClosed (toWeakSpace ℝ E '' (S : Set E)) := by
  rw [← closure_eq_iff_isClosed,← closure_eq_iff_isClosed,← S.convex.toWeakSpace_closure ℝ]
  exact (toWeakSpace ℝ E).injective.image_injective.eq_iff.symm
abbrev WeakAndStrongClosedSubspacesAgree := @problem_12_4_15 -- 294:36-41 Convex.toWeakSpace_closure

def p291_l16 (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' closedBall 0 1
abbrev DualUnitDisc := p291_l16 -- 291:15-17
theorem theorem_12_4_2 : IsCompact (DualUnitDisc E) ∧ T2Space (DualUnitDisc E) :=
  ⟨WeakDual.isCompact_closedBall 0 1,inferInstance⟩
abbrev WeakStarCompactUnitDisc := @theorem_12_4_2 -- 291:15-39 WeakDual.isCompact_closedBall

theorem problem_12_4_116_a (S : Set E) (dense : Dense S) :
    IsEmbedding (fun g : DualUnitDisc E => fun x : S => g.val x) := by
  haveI : CompactSpace (DualUnitDisc E) := isCompact_iff_compactSpace.mp theorem_12_4_2.1
  refine (Continuous.isClosedEmbedding
    (continuous_pi fun x : S => (WeakDual.eval_continuous (x : E)).comp continuous_subtype_val)
    ?_).isEmbedding
  intro g h equal
  exact Subtype.ext (DFunLike.ext' ((map_continuous g.val).ext_on dense
    (map_continuous h.val) (fun x member => congrFun equal ⟨x,member⟩)))
abbrev DenseEvaluationsInduceDiscTopology := @problem_12_4_116_a -- 296:18-21
theorem problem_12_4_116_b [SeparableSpace E] :
    CompactSpace (DualUnitDisc E) ∧ MetrizableSpace (DualUnitDisc E) :=
  ⟨isCompact_iff_compactSpace.mp theorem_12_4_2.1,
    WeakDual.metrizable_of_isCompact ℝ E _ theorem_12_4_2.1⟩
abbrev SeparablePredualMetrizesDisc := @problem_12_4_116_b -- 296:22-23 WeakDual.metrizable_of_isCompact

private def dualBall (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' closedBall 0 (n : ℝ)

theorem problem_12_4_102_a : SigmaCompactSpace (WeakDual ℝ E) := by
  refine ⟨⟨dualBall E,fun n => WeakDual.isCompact_closedBall _ _,?_⟩⟩
  ext f
  obtain ⟨n,upper⟩ := exists_nat_ge ‖f.toStrongDual‖
  have member : f ∈ dualBall E n := by simpa [dualBall,mem_closedBall] using upper
  have covered : f ∈ ⋃ n, dualBall E n := mem_iUnion.mpr ⟨n,member⟩
  simp only [covered,mem_univ]
abbrev WeakDualCountableCompactCover := @problem_12_4_102_a -- 294:49-52
theorem problem_12_4_102_b : LindelofSpace (WeakDual ℝ E) := by
  haveI := problem_12_4_102_a (E := E)
  infer_instance
abbrev WeakDualLindelof := @problem_12_4_102_b -- 294:49-52
theorem problem_12_4_102_c : NormalSpace (WeakDual ℝ E) := by
  haveI := problem_12_4_102_b (E := E)
  infer_instance
abbrev WeakDualNormal := @problem_12_4_102_c -- 294:49-52
theorem problem_12_4_201_a [CompleteSpace E] : Chapter08.Hemicompact (WeakDual ℝ E) := by
  refine ⟨range (dualBall E),countable_range _,?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨WeakDual.isClosed_closedBall _ _,WeakDual.isCompact_closedBall _ _⟩
  intro K valid
  have bound : Bornology.IsBounded K :=
    WeakDual.isBounded_iff_isVonNBounded.mpr (valid.2.isVonNBounded ℝ)
  obtain ⟨M,upper⟩ := (isBounded_iff_subset_closedBall (0 : StrongDual ℝ E)).mp
    (WeakDual.isBounded_toWeakDual_preimage_iff_isBounded.mpr bound)
  obtain ⟨n,large⟩ := exists_nat_ge M
  refine ⟨dualBall E n,mem_range_self n,?_⟩
  intro f member
  change f.toStrongDual ∈ closedBall (0 : StrongDual ℝ E) (n : ℝ)
  exact closedBall_subset_closedBall large
    (upper (show f.toStrongDual ∈ StrongDual.toWeakDual ⁻¹' K by simpa using member))
abbrev BanachWeakDualHemicompact := @problem_12_4_201_a -- 297:12-13 WeakDual.isBounded_iff_isVonNBounded
end Seminormed

section Normed
universe u
variable {E : Type u} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem corollary_12_4_2 : T2Space (WeakSpace ℝ E) := inferInstance
abbrev WeakNormedSpaceSeparated := @corollary_12_4_2 -- 290:35-40
theorem example_12_4_6 [LocallyCompactSpace E] : FiniteDimensional ℝ E :=
  .of_locallyCompactSpace ℝ
abbrev LocallyCompactNormedSpaceFiniteDimensional := @example_12_4_6 -- 291:3-12 FiniteDimensional.of_locallyCompactSpace
abbrev p291_l44 := E →ₗᵢ[ℝ] F
abbrev LinearCongruence := @p291_l44 -- 291:44-46 =LinearIsometry
theorem p291_l49 (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    CompleteSpace C(K,ℝ) := inferInstance
abbrev ContinuousRealFunctionsComplete := p291_l49 -- 291:47-49

def corollary_12_4_5 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    letI : CompactSpace (DualUnitDisc E) := isCompact_iff_compactSpace.mp theorem_12_4_2.1
    E →ₗᵢ[ℝ] C(DualUnitDisc E,ℝ) := by
  letI : CompactSpace (DualUnitDisc E) := isCompact_iff_compactSpace.mp theorem_12_4_2.1
  let evaluation : E →ₗ[ℝ] C(DualUnitDisc E,ℝ) := {
    toFun := fun x => ⟨fun g => g.val x,(WeakDual.eval_continuous x).comp continuous_subtype_val⟩
    map_add' := fun x y => ContinuousMap.ext fun g => map_add g.val x y
    map_smul' := fun a x => ContinuousMap.ext fun g => map_smul g.val a x }
  refine ⟨evaluation,fun x => le_antisymm ?_ ?_⟩
  · apply (ContinuousMap.norm_le _ (norm_nonneg x)).mpr
    intro g
    have unit : ‖g.val.toStrongDual‖ ≤ 1 := by
      simpa [mem_closedBall] using
        (show g.val.toStrongDual ∈ closedBall 0 1 from g.property)
    exact (g.val.toStrongDual.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) unit)
  obtain ⟨g,unit,attained⟩ := exists_dual_vector'' ℝ x
  have member : g.toWeakDual ∈ DualUnitDisc E := by
    simpa [DualUnitDisc,p291_l16,mem_closedBall] using unit
  have lower := (evaluation x).norm_coe_le_norm (⟨g.toWeakDual,member⟩ : DualUnitDisc E)
  change ‖g x‖ ≤ ‖evaluation x‖ at lower
  simpa [attained] using lower
abbrev IsometryIntoContinuousFunctionsOnDualDisc := corollary_12_4_5 -- 292:3-17 exists_dual_vector''
theorem problem_12_4_117 [SeparableSpace E] :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K),
      MetrizableSpace K ∧ Nonempty (E →ₗᵢ[ℝ] C(K,ℝ)) :=
  ⟨↥(DualUnitDisc E),inferInstance,problem_12_4_116_b.1,problem_12_4_116_b.2,⟨corollary_12_4_5 E⟩⟩
abbrev SeparableSpaceCongruenceIntoCompactMetricFunctions := @problem_12_4_117 -- 296:24-25

variable [CompleteSpace E]
theorem theorem_12_4_4 (sequence : ℕ → StrongDual ℝ E)
    (bounded : ∀ x, ∃ M, ∀ n, ‖sequence n x‖ ≤ M) : ∃ M, ∀ n, ‖sequence n‖ ≤ M :=
  banach_steinhaus bounded
abbrev UniformBoundednessOfSequence := @theorem_12_4_4 -- 293:6-22 banach_steinhaus
theorem problem_12_4_119 {u : ℕ → ℝ} {b : ℝ} (limit : Tendsto u atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u i) atTop (𝓝 b) :=
  limit.cesaro
abbrev CesaroConvergence := @problem_12_4_119 -- 296:32-38 Filter.Tendsto.cesaro
variable [CompleteSpace F]
theorem problem_12_4_125 (f : E →L[ℝ] F) (onto : Function.Surjective f) :
    IsOpenMap f := f.isOpenMap onto
abbrev BanachOpenMapping := @problem_12_4_125 -- 296:64-71 ContinuousLinearMap.isOpenMap
theorem problem_12_4_123 (f : E →L[ℝ] F) (bijective : Function.Bijective f) :
    IsHomeomorph f := ⟨f.continuous,problem_12_4_125 f bijective.2,bijective⟩
abbrev BanachInverseMapping := @problem_12_4_123 -- 296:61-62
theorem problem_12_4_124 (identification : E ≃ₗ[ℝ] F) (compared : Continuous identification) :
    Continuous identification.symm := identification.continuous_symm compared
abbrev ComparableCompleteNormsEquivalent := @problem_12_4_124 -- 296:63 LinearEquiv.continuous_symm
theorem problem_12_4_126 (f : E →ₗ[ℝ] F) (closed : IsClosed (f.graph : Set (E × F))) :
    Continuous f := f.continuous_of_isClosed_graph closed
abbrev BanachClosedGraph := @problem_12_4_126 -- 296:72-297:11 LinearMap.continuous_of_isClosed_graph
end Normed

end Wilansky.TopologyForAnalysis.Chapter12
