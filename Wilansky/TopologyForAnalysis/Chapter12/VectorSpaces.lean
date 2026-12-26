import Wilansky.TopologyForAnalysis.Chapter12.InvariantMetrization
import Wilansky.TopologyForAnalysis.Chapter12.RealEndomorphisms
import Wilansky.TopologyForAnalysis.Chapter06.NonnormalPowers
import Mathlib.Analysis.LocallyConvex.Basic
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.Convex.PathConnected

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Topology Filter TopologicalSpace
open scoped Pointwise Uniformity BoundedContinuousFunction

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
abbrev p287_l19 (E : Type*) [AddCommGroup E] := Module ℝ E
abbrev RealVectorSpace := p287_l19 -- 287:19-28 =Module
theorem p287_l29 (x y : E) (a : ℝ) :
    (0 : ℝ) • x = 0 ∧ a • (x-y) = a • x - a • y := ⟨zero_smul _ _,smul_sub _ _ _⟩
abbrev ZeroScalarAndDifference := @p287_l29 -- 287:29-32
theorem p287_l34 (n : ℕ) (T : Type*) [TopologicalSpace T] :
    Nonempty (Module ℝ (Fin n → ℝ)) ∧ Nonempty (Module ℝ C(T,ℝ)) ∧
      Nonempty (Module ℝ (T →ᵇ ℝ)) :=
  ⟨⟨inferInstance⟩,⟨inferInstance⟩,⟨inferInstance⟩⟩
abbrev CoordinateAndFunctionSpaces := p287_l34 -- 287:34-36
abbrev p287_l39 (a : ℝ) (S : Set E) := a • S
abbrev ScalarImage := @p287_l39 -- 287:37-39 =Set.smulSet
def p287_l40 (t : TopologicalSpace E) :=
  @IsTopologicalAddGroup E t _ ∧ @ContinuousSMul ℝ E _ _ t
abbrev VectorTopology := @p287_l40 -- 287:40-48
abbrev p287_l48 (E : Type*) [AddCommGroup E] [Module ℝ E] [m : PseudoMetricSpace E] :=
  VectorTopology m.toUniformSpace.toTopologicalSpace
abbrev SemimetricVectorSpace := p287_l48 -- 287:48-50
abbrev p288_l40 := E →ₗ[ℝ] F
abbrev RealLinearMap := @p288_l40 -- 288:40-42 =LinearMap
abbrev p288_l43 (E : Type*) [AddCommGroup E] [Module ℝ E] := E →ₗ[ℝ] ℝ
abbrev RealLinearFunctional := p288_l43 -- 288:42-43 =Module.Dual
abbrev p292_l20 (S : Set E) := Balanced ℝ S
abbrev BalancedSet := @p292_l20 -- 292:20 =Balanced
abbrev p292_l21 (S : Set E) := Absorbent ℝ S
abbrev AbsorbingSet := @p292_l21 -- 292:20-21 =Absorbent
theorem equation_12_4_1 (x y : E) (a b : ℝ) :
    a • x - b • y = a • (x-y) + (a-b) • y := by rw [smul_sub,sub_smul]; abel
abbrev SplitScalarProductDifference := @equation_12_4_1 -- 292:38-40

theorem problem_12_4_2 : VectorTopology (E := E) ⊤ := by
  letI : TopologicalSpace E := ⊤
  exact ⟨inferInstance,⟨continuous_top⟩⟩
abbrev IndiscreteVectorTopology := @problem_12_4_2 -- 293:38-39
theorem problem_12_4_3_a :
    Chapter03.IsFilterBase {({0} : Set E)} ∧ ({0} : Set E) + {0} ⊆ {0} ∧
      Balanced ℝ ({0} : Set E) := by
  refine ⟨⟨singleton_nonempty _,?_,?_⟩,by simp,?_⟩
  · rintro _ rfl
    exact singleton_nonempty _
  · rintro _ rfl _ rfl
    exact ⟨_,rfl,subset_inter Subset.rfl Subset.rfl⟩
  intro a _
  simp
abbrev SingletonZeroBasisPassesAdditionAndBalance := @problem_12_4_3_a -- 293:40-41
theorem problem_12_4_3_b [Nontrivial E] : ¬ Absorbent ℝ ({0} : Set E) := by
  change ¬ Absorbent ℝ ((⊥ : Submodule ℝ E) : Set E)
  exact fun absorbed => bot_ne_top absorbed.submodule_eq_top
abbrev ZeroSingletonFailsAbsorption := @problem_12_4_3_b -- 293:40-41 Absorbent.submodule_eq_top

theorem theorem_12_4_3 {B : Set (Set E)} (base : Chapter03.IsFilterBase B)
    (shrink : ∀ U ∈ B, ∃ V ∈ B, V + V ⊆ U)
    (balanced : ∀ U ∈ B, Balanced ℝ U) (absorbing : ∀ U ∈ B, Absorbent ℝ U) :
    ∃! t : TopologicalSpace E, VectorTopology t ∧
      (@nhds E t 0).HasBasis (fun U => U ∈ B) id := by
  have centered (U : Set E) (member : U ∈ B) : (0 : E) ∈ U := by
    obtain ⟨x,hit⟩ := base.nonempty U member
    exact balanced U member (a := (0 : ℝ)) (by simp) ⟨x,hit,zero_smul _ _⟩
  have scales (n : ℕ) (U : Set E) (member : U ∈ B) :
      ∃ V ∈ B, ((2 : ℝ)^n) • V ⊆ U := by
    induction n generalizing U with
    | zero => exact ⟨U,member,by simp⟩
    | succ n step =>
      obtain ⟨W,inside,small⟩ := shrink U member
      obtain ⟨V,valid,fits⟩ := step W inside
      refine ⟨V,valid,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      have hit := fits (show (2 : ℝ)^n • x ∈ ((2 : ℝ)^n) • V from ⟨x,hx,rfl⟩)
      change ((2 : ℝ)^(n+1)) • x ∈ U
      rw [pow_succ',mul_smul,two_smul]
      exact small ⟨_,hit,_,hit,rfl⟩
  let additive := addGroupFilterBasisOfComm B base.inhabited
    (fun U V hu hv => base.refines U hu V hv) centered shrink
    (fun U member => ⟨U,member,fun _ hit => (balanced U member).neg_mem_iff.mpr hit⟩)
  let data : ModuleFilterBasis ℝ E := {
    toAddGroupFilterBasis := additive
    smul' := fun {U} member => by
      refine ⟨Metric.closedBall 0 1,Metric.closedBall_mem_nhds _ zero_lt_one,U,member,?_⟩
      rintro _ ⟨a,ha,x,hx,rfl⟩
      exact balanced U member (a := a) (by simpa using Metric.mem_closedBall.mp ha)
        ⟨x,hx,rfl⟩
    smul_left' := fun a {U} member => by
      obtain ⟨n,large⟩ := pow_unbounded_of_one_lt ‖a‖ (show (1 : ℝ) < 2 by norm_num)
      obtain ⟨V,valid,small⟩ := scales n U member
      refine ⟨V,valid,fun x hit => small ((balanced V valid).smul_mono
        (show ‖a‖ ≤ ‖(2 : ℝ)^n‖ by simpa [Real.norm_eq_abs] using large.le) ⟨x,hit,rfl⟩)⟩
    smul_right' := fun x {U} member => by
      filter_upwards [(absorbing U member x).eventually_nhds_zero (centered U member)]
        with a hit using hit (mem_singleton x) }
  refine ⟨data.topology,⟨⟨additive.isTopologicalAddGroup,data.continuousSMul⟩,
    additive.nhds_zero_hasBasis⟩,?_⟩
  rintro t ⟨valid,localBase⟩
  exact IsTopologicalAddGroup.ext valid.1 additive.isTopologicalAddGroup
    (localBase.eq_of_same_basis additive.nhds_zero_hasBasis)
abbrev UniqueTopologyFromBalancedAbsorbingBasis := @theorem_12_4_3 -- 292:22-59 ModuleFilterBasis.topology

theorem problem_12_4_9_a (family : Set (TopologicalSpace E))
    (valid : ∀ t ∈ family, VectorTopology t) : VectorTopology (sInf family) :=
  ⟨topologicalAddGroup_sInf fun t member => (valid t member).1,
    continuousSMul_sInf fun t member => (valid t member).2⟩
abbrev JoinOfVectorTopologies := @problem_12_4_9_a -- 294:13-14 continuousSMul_sInf
section Families
variable {ι : Type*} {spaces : ι → Type*} [∀ i, AddCommGroup (spaces i)]
  [∀ i, Module ℝ (spaces i)] [topologies : ∀ i, TopologicalSpace (spaces i)]
  [∀ i, IsTopologicalAddGroup (spaces i)] [∀ i, ContinuousSMul ℝ (spaces i)]
theorem problem_12_4_9_b (tests : ∀ i, E →ₗ[ℝ] spaces i) :
    VectorTopology (⨅ i, TopologicalSpace.induced (tests i) (topologies i)) :=
  ⟨topologicalAddGroup_iInf fun i => topologicalAddGroup_induced (tests i),
    continuousSMul_iInf fun i => continuousSMul_induced (tests i)⟩
abbrev InitialVectorTopologyByLinearMaps := @problem_12_4_9_b -- 294:14-16 continuousSMul_induced
theorem problem_12_4_9_c : VectorTopology (E := ∀ i, spaces i) inferInstance :=
  ⟨inferInstance,inferInstance⟩
abbrev ProductVectorTopology := @problem_12_4_9_c -- 294:14-16
end Families
theorem problem_12_4_101 :
    VectorTopology (E := ℝ → ℝ) inferInstance ∧ ¬ NormalSpace (ℝ → ℝ) :=
  ⟨⟨inferInstance,inferInstance⟩,Chapter06.problem_6_7_203_b⟩
abbrev NonnormalRealVectorPower := problem_12_4_101 -- 294:46-47

variable [t : TopologicalSpace E]

theorem p288_l04 [DiscreteTopology E] {x : E} (nonzero : x ≠ 0) :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) ∧
    ¬ Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • x) atTop (𝓝 (0 : E)) := by
  refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat,fun limit => ?_⟩
  obtain ⟨n,vanishes⟩ := (limit.eventually
    ((isOpen_discrete ({0} : Set E)).eventually_mem (mem_singleton 0))).exists
  exact smul_ne_zero (show 1 / ((n : ℝ) + 1) ≠ 0 by positivity) nonzero vanishes
abbrev DiscreteScalarActionFailsSequentialContinuity := @p288_l04 -- 288:3-5
abbrev p288_l44 (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] := E →L[ℝ] ℝ
abbrev ContinuousRealDual := p288_l44 -- 288:43-45 =ContinuousLinearMap
abbrev p288_l46 (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] := WeakSpace ℝ E
abbrev WeakRealSpace := p288_l46 -- 288:45-47 =WeakSpace
theorem p288_l47 : Continuous (toWeakSpace ℝ E) := (toWeakSpaceCLM ℝ E).continuous
abbrev WeakTopologyCoarser := @p288_l47 -- 288:47-49 toWeakSpaceCLM

theorem p288_l48 {X : Type*} [TopologicalSpace X] (g : X → E) :
    Continuous (toWeakSpace ℝ E ∘ g) ↔
      ∀ f : ContinuousRealDual E, Continuous (fun x => f (g x)) := by
  let tests := fun x : WeakSpace ℝ E => fun f : ContinuousRealDual E =>
    f ((toWeakSpace ℝ E).symm x)
  have inducing : IsInducing tests := ⟨rfl⟩
  rw [inducing.continuous_iff]
  exact continuous_pi_iff
abbrev WeakTopologyIsInitialForContinuousLinearForms := @p288_l48 -- 288:48-49
def p288_l50 (x : E) : ContinuousRealDual E →ₗ[ℝ] ℝ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
abbrev DualEvaluation := @p288_l50 -- 288:49-51
def p288_l51 (S : Set E) (_inhabited : S.Nonempty) : TopologicalSpace (ContinuousRealDual E) :=
  TopologicalSpace.induced (fun f : ContinuousRealDual E => fun x : S => f x) inferInstance
abbrev RestrictedWeakStar := @p288_l51 -- 288:51-55
abbrev p288_l55 (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] := WeakDual ℝ E
abbrev WeakStarDual := p288_l55 -- 288:55-56 =WeakDual
theorem problem_12_4_14_a {S : Set E} (inhabited : S.Nonempty) (dense : Dense S) :
    @T2Space (ContinuousRealDual E) (RestrictedWeakStar S inhabited) := by
  letI : TopologicalSpace (ContinuousRealDual E) := RestrictedWeakStar S inhabited
  suffices injective : Function.Injective (fun f : ContinuousRealDual E => fun x : S => f x) from
    injective.isEmbedding_induced.t2Space
  intro f g equal
  exact DFunLike.ext' (f.continuous.ext_on dense g.continuous
    (fun x member => congrFun equal ⟨x,member⟩))
abbrev DenseEvaluationsSeparateDual := @problem_12_4_14_a -- 294:33-34

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

theorem p287_l42 :
    LeftStructure (Multiplicative E) = RightStructure (Multiplicative E) ∧
    LeftStructure (Multiplicative E) = BilateralStructure (Multiplicative E) ∧
    (𝓤[RightStructure (Multiplicative E)]).HasBasis (fun U => U ∈ 𝓝 (0 : E))
      (fun U => {p : E × E | p.1 - p.2 ∈ U}) := by
  obtain ⟨same,both⟩ := p272_l51 (A := Multiplicative E)
  refine ⟨same,both,?_⟩
  simp only [sub_eq_add_neg]
  exact problem_12_1_18_orientation (G := Multiplicative E)
abbrev VectorUniformityByDifferences := @p287_l42 -- 287:42-47
theorem problem_12_4_1_a : CompletelyRegularSpace E := by
  letI := IsTopologicalAddGroup.rightUniformSpace E
  infer_instance
abbrev VectorSpacesCompletelyRegular := @problem_12_4_1_a -- 293:36-37
theorem problem_12_4_1_b : T35Space E ↔ IsClosed ({0} : Set E) := by
  rw [← IsTopologicalAddGroup.t2Space_iff_zero_closed]
  exact ⟨fun separated => by infer_instance,
    fun separated => @T35Space.mk E t inferInstance problem_12_4_1_a⟩
abbrev VectorTychonoffTest := @problem_12_4_1_b -- 293:36-37
theorem problem_12_4_6 {a : ℝ} (nonzero : a ≠ 0) :
    IsHomeomorph (fun x : E => a • x) :=
  (Homeomorph.smulOfNeZero a nonzero : E ≃ₜ E).isHomeomorph
abbrev NonzeroDilationHomeomorphism := @problem_12_4_6 -- 293:54-55 Homeomorph.smulOfNeZero
theorem problem_12_4_7_a (a : ℝ) (A : Set E) : a • closure A ⊆ closure (a • A) :=
  (continuous_const.smul continuous_id).continuousOn.image_closure
abbrev DilationRespectsClosure := @problem_12_4_7_a -- 294:8-10
theorem problem_12_4_7_b {a : ℝ} (nonzero : a ≠ 0) (A : Set E) :
    a • closure A = closure (a • A) := (Homeomorph.smulOfNeZero a nonzero).image_closure A
abbrev NonzeroDilationCommutesWithClosure := @problem_12_4_7_b -- 294:8-10
abbrev problem_12_4_8 (S : Submodule ℝ E) := S.topologicalClosure
abbrev VectorSubspaceClosure := @problem_12_4_8 -- 294:11-12 =Submodule.topologicalClosure
theorem problem_12_4_12 {U : Set E} (near : U ∈ 𝓝 0) : Absorbent ℝ U :=
  absorbent_nhds_zero near
abbrev VectorNeighborhoodsAbsorb := @problem_12_4_12 -- 294:26 absorbent_nhds_zero
theorem problem_12_4_104 (f : E →ₗ[ℝ] ℝ) : Continuous f ↔ IsClosed (f.ker : Set E) :=
  f.continuous_iff_isClosed_ker
abbrev LinearFormClosedKernelCriterion := @problem_12_4_104 -- 295:20-23 LinearMap.continuous_iff_isClosed_ker
theorem problem_12_4_109 : ConnectedSpace E := by
  exact connectedSpace_iff_univ.mpr (convex_univ.isConnected univ_nonempty)
abbrev RealVectorSpacesConnected := @problem_12_4_109 -- 295:36-39
theorem example_12_4_1 [Nontrivial E] : ¬ DiscreteTopology E := by
  intro discrete
  exact problem_12_4_3_b (E := E) (problem_12_4_12 (isOpen_discrete _ |>.mem_nhds rfl))
abbrev NontrivialVectorTopologyNotDiscrete := @example_12_4_1 -- 287:51-288:7
theorem problem_12_4_110_a (S : Submodule ℝ E) (proper : S ≠ ⊤) :
    ¬ Absorbent ℝ (S : Set E) := fun absorbs => proper absorbs.submodule_eq_top
abbrev ProperSubspacesCannotAbsorb := @problem_12_4_110_a -- 295:40-43 Absorbent.submodule_eq_top
theorem problem_12_4_110_b (S : Submodule ℝ E) (proper : S ≠ ⊤) :
    interior (S : Set E) = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨x,inside⟩
  have opened := S.toAddSubgroup.isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.mp inside)
  exact problem_12_4_110_a S proper (problem_12_4_12 (opened.mem_nhds S.zero_mem))
abbrev ProperSubspacesHaveEmptyInterior := @problem_12_4_110_b -- 295:44-45
theorem problem_12_4_112 (S : Submodule ℝ E) (maximal : IsCoatom S) :
    IsClosed (S : Set E) ∨ Dense (S : Set E) := S.isClosed_or_dense_of_isCoatom maximal
abbrev MaximalSubspaceClosedOrDense := @problem_12_4_112 -- 295:52-53 Submodule.isClosed_or_dense_of_isCoatom

end Wilansky.TopologyForAnalysis.Chapter12
