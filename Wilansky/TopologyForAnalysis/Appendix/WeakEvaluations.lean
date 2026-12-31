import Wilansky.TopologyForAnalysis.Chapter08.Remainders
import Wilansky.TopologyForAnalysis.Chapter10.Finiteness
import Wilansky.TopologyForAnalysis.Chapter11.Completeness
import Wilansky.TopologyForAnalysis.Chapter12.Duality
import Wilansky.TopologyForAnalysis.Chapter12.Hyperplanes
import Wilansky.TopologyForAnalysis.Chapter12.VectorExamples
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.NatEmbedding

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace Chapter08 Chapter12
open scoped BoundedContinuousFunction

variable {X : Type*} [TopologicalSpace X] [T35Space X]

private def asBoundedReal (test : C(X,unitInterval)) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (test x).val,continuous_subtype_val.comp test.continuous⟩ 1 (by
      intro x y
      change dist (test x).val (test y).val ≤ 1
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [(test x).property.1,(test x).property.2,
        (test y).property.1,(test y).property.2])

theorem p386_l47 :
    ∃ extension : C(Beta X,DualUnitDisc (X →ᵇ ℝ)), IsEmbedding extension ∧
      ∀ x : X, ∀ f : X →ᵇ ℝ, (extension (eta x)).val f = f x := by
  haveI : CompactSpace (DualUnitDisc (X →ᵇ ℝ)) :=
    isCompact_iff_compactSpace.mp theorem_12_4_2.1
  let evaluate : X → WeakDual ℝ (X →ᵇ ℝ) := fun x => BoundedContinuousFunction.evalCLM ℝ x
  have bounded (x : X) : evaluate x ∈ DualUnitDisc (X →ᵇ ℝ) := by
    change dist (evaluate x).toStrongDual 0 ≤ 1
    refine (dist_zero_right (evaluate x).toStrongDual).trans_le ?_
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    exact f.norm_coe_le_norm x
  let evaluations : C(X,DualUnitDisc (X →ᵇ ℝ)) :=
    ⟨fun x => ⟨evaluate x,bounded x⟩,(problem_12_4_103 X).2.continuous.subtype_mk bounded⟩
  let extension := extendCompact evaluations
  have agrees (x : X) : extension (eta x) = evaluations x := extendCompact_eta evaluations x
  have coordinate (test : C(X,unitInterval)) :
      (fun z : Beta X => (extension z).val (asBoundedReal test)) =
        fun z : Beta X => (z.val test).val := by
    apply Continuous.ext_on etaDense
      ((WeakDual.eval_continuous _).comp (continuous_subtype_val.comp extension.continuous))
      (continuous_subtype_val.comp ((continuous_apply test).comp continuous_subtype_val))
    rintro _ ⟨x,rfl⟩
    exact congrArg (fun p : DualUnitDisc (X →ᵇ ℝ) => p.val (asBoundedReal test)) (agrees x)
  refine ⟨extension,(extension.continuous.isClosedEmbedding ?_).isEmbedding,
    fun x f => congrArg (fun p : DualUnitDisc (X →ᵇ ℝ) => p.val f) (agrees x)⟩
  intro z w same
  apply Subtype.ext
  funext test
  apply Subtype.ext
  rw [← congrFun (coordinate test) z,← congrFun (coordinate test) w,same]
abbrev StoneCechEmbedsInWeakStarEvaluationDisc := @p386_l47

def NormReflexive (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)

theorem p356_l39 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (reflexive : NormReflexive E) : CompleteSpace E := by
  let j := NormedSpace.inclusionInDoubleDualLi (E := E) ℝ
  exact (j.isometry.isUniformInducing.completeSpace_congr reflexive).mpr inferInstance
abbrev ReflexiveNormedSpaceComplete := @p356_l39

theorem p361_l61 [FiniteDimensional ℝ (X →ᵇ ℝ)] : Finite X := by
  by_contra! infinite
  obtain ⟨U,many,opened,apart⟩ := exists_seq_infinite_isOpen_pairwise_disjoint X
  choose x hit using fun n => (many n).nonempty
  obtain ⟨f,peak,supported,bounds⟩ := Chapter10.p212_l12 opened hit
  let bump := fun n => asBoundedReal (⟨fun y => ⟨f n y,bounds n y⟩,
    (f n).continuous.subtype_mk _⟩ : C(X,unitInterval))
  let sample : (X →ᵇ ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun g n => g (x n)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have basis : sample ∘ bump = fun n => Pi.single n (1 : ℝ) := by
    funext n m
    change f n (x m) = (Pi.single n (1 : ℝ) : ℕ → ℝ) m
    by_cases same : m = n
    · subst m
      simpa using peak n
    rw [Pi.single_eq_of_ne same]
    exact Classical.byContradiction fun active =>
      disjoint_left.mp (apart same) (hit m) (supported n active)
  have independent : LinearIndependent ℝ bump := by
    apply LinearIndependent.of_comp sample
    rw [basis]
    exact Pi.linearIndependent_single_one ℕ ℝ
  exact Module.Finite.not_linearIndependent_of_infinite _ independent
abbrev FiniteDimensionalBoundedFunctionsForceFiniteness := @p361_l61

-- A nonmeagre hyperplane in the Banach space of bounded sequences
-- cannot be closed: a proper subspace has empty interior.
theorem p356_l64 : ∃ H : Submodule ℝ (ℕ →ᵇ ℝ),
    IsCoatom H ∧ Chapter09.SecondInItself H ∧ ¬ CompleteSpace H := by
  have infinite : ¬ FiniteDimensional ℝ (ℕ →ᵇ ℝ) := by
    intro finite
    exact (p361_l61 (X := ℕ)).false
  obtain ⟨H,maximal,large⟩ := problem_12_4_203 infinite
    (not_isMeagre_of_isOpen isOpen_univ univ_nonempty)
  refine ⟨H,maximal,Or.inr ?_,fun complete => ?_⟩
  · intro small
    apply large
    simpa using IsInducing.subtypeVal.isMeagre_image (show IsMeagre (univ : Set H) from small)
  have closed := (Chapter11.problem_11_3_8_b (H : Set (ℕ →ᵇ ℝ))).mp complete
  apply large
  apply IsNowhereDense.isMeagre
  rw [IsNowhereDense,closed.closure_eq,problem_12_4_110_b H maximal.1]
abbrev NonmeagreNormedHyperplaneNotComplete := p356_l64

open Classical in
private theorem complementProbe (H : C(Beta X,DualUnitDisc (X →ᵇ ℝ)))
    (agrees : ∀ x : X, ∀ f : X →ᵇ ℝ, (H (eta x)).val f = f x) (z : Beta X) :
    ∃ b : StrongDual ℝ (StrongDual ℝ (X →ᵇ ℝ)), ∀ y : Beta X,
      b (H y).val.toStrongDual = if y = z then (0 : ℝ) else 1 := by
  let E := X →ᵇ ℝ
  let D := DualUnitDisc (StrongDual ℝ E)
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp theorem_12_4_2.1
  -- Interpolate the complement of a singleton on every finite sample of βX.
  let target := fun y : Beta X => if y = z then (0 : ℝ) else 1
  let value := fun (y : Beta X) (b : D) => b.val (H y).val.toStrongDual
  let fits := fun S : Finset (Beta X) => {b : D | ∀ y ∈ S, value y b = target y}
  have closed (S) : IsClosed (fits S) := by
    simp only [fits,setOf_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_eq ((WeakDual.eval_continuous (H y).val.toStrongDual).comp
        continuous_subtype_val) continuous_const
  have directed : Directed (· ⊇ ·) fits := by
    intro S T
    exact ⟨S ∪ T,fun _ h y hy => h y (Finset.mem_union_left _ hy),
      fun _ h y hy => h y (Finset.mem_union_right _ hy)⟩
  have possible (S : Finset (Beta X)) : (fits S).Nonempty := by
    obtain ⟨g,zero,one,bounds⟩ := Chapter04.p081_l08 (isClosed_singleton (x := z))
      (S.erase z).finite_toSet.isClosed (disjoint_singleton_left.mpr (by simp))
    let f := asBoundedReal (⟨fun x : X => ⟨g (eta x),bounds (eta x)⟩,
      (g.continuous.comp etaContinuous).subtype_mk _⟩ : C(X,unitInterval))
    have small : ‖f‖ ≤ 1 := by
      apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
      intro x
      change ‖g (eta x)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (bounds _).1]
      exact (bounds _).2
    have same : (fun y => (H y).val f) = g := by
      apply Continuous.ext_on etaDense
        ((WeakDual.eval_continuous f).comp (continuous_subtype_val.comp H.continuous)) g.continuous
      rintro _ ⟨x,rfl⟩
      exact agrees x f
    let b := NormedSpace.inclusionInDoubleDual ℝ E f
    have member : b.toWeakDual ∈ D := by
      change dist b 0 ≤ 1
      exact (dist_zero_right b).trans_le ((NormedSpace.double_dual_bound ℝ E f).trans small)
    refine ⟨⟨b.toWeakDual,member⟩,fun y hy => ?_⟩
    change (H y).val f = target y
    rw [congrFun same y]
    by_cases eq : y = z
    · subst y
      exact (show g z = 0 from zero rfl).trans (if_pos rfl).symm
    exact (show g y = 1 from one (Finset.mem_erase.mpr ⟨eq,hy⟩)).trans (if_neg eq).symm
  obtain ⟨b,all⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    fits directed possible (fun S => (closed S).isCompact) closed
  exact ⟨b.val.toStrongDual,fun y => mem_iInter.mp all {y} y (Finset.mem_singleton_self y)⟩

-- Table 9, printed p. 340 (PDF 360:78). Restriction to bounded functions
-- is continuous for the strong duals, even when X is not locally compact.
theorem p360_l78
    (reflexive : ∀ b : StrongDual ℝ (StrongDual ℝ C(X,ℝ)),
      ∃ f : C(X,ℝ), ∀ u : StrongDual ℝ C(X,ℝ), u f = b u) :
    DiscreteTopology X := by
  classical
  obtain ⟨H,_,agrees⟩ := p386_l47 (X := X)
  let inclusion : (X →ᵇ ℝ) →L[ℝ] C(X,ℝ) :=
    { toFun := fun f => f.toContinuousMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by
        apply ContinuousMap.continuous_of_continuous_uncurry
        exact (continuous_eval : Continuous (fun z : (X →ᵇ ℝ) × X => z.1 z.2)) }
  let restrict : StrongDual ℝ C(X,ℝ) →L[ℝ] StrongDual ℝ (X →ᵇ ℝ) :=
    inclusion.precomp ℝ
  have evaluation (y : X) :
      restrict (ContinuousMap.evalCLM ℝ y) = (H (eta y)).val.toStrongDual :=
    ContinuousLinearMap.ext fun f => (agrees y f).symm
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  obtain ⟨b,values⟩ := complementProbe H agrees (eta x)
  obtain ⟨f,represents⟩ := reflexive (b.comp restrict)
  have formula (y : X) : f y = if eta y = eta x then (0 : ℝ) else 1 := by
    exact (represents (ContinuousMap.evalCLM ℝ y)).trans
      ((congrArg b (evaluation y)).trans (values (eta y)))
  have singleton : ({x} : Set X) = f ⁻¹' ({1}ᶜ : Set ℝ) := by
    ext y
    change y = x ↔ f y ≠ 1
    rw [formula]
    by_cases eq : y = x
    · simp [eq]
    · have ne : eta y ≠ eta x := fun h => eq (etaEmbedding.injective h)
      simp [eq,ne]
  rw [singleton]
  exact isOpen_compl_singleton.preimage f.continuous
abbrev ReflexiveCompactOpenFunctionsForceDiscreteness := @p360_l78

theorem p361_l62 (reflexive : NormReflexive (X →ᵇ ℝ)) : Finite X := by
  classical
  obtain ⟨H,_,agrees⟩ := p386_l47 (X := X)
  haveI : DiscreteTopology (Beta X) := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro z
    obtain ⟨b,values⟩ := complementProbe H agrees z
    obtain ⟨f,represents⟩ := reflexive b
    let target := fun y : Beta X => if y = z then (0 : ℝ) else 1
    have formula (y : Beta X) : (H y).val f = target y := by
      change NormedSpace.inclusionInDoubleDual ℝ (X →ᵇ ℝ) f (H y).val.toStrongDual = target y
      rw [represents]
      exact values y
    have singleton : ({z} : Set (Beta X)) = (fun y => (H y).val f) ⁻¹' ({1}ᶜ : Set ℝ) := by
      ext y
      change y = z ↔ (H y).val f ≠ 1
      rw [formula]
      by_cases eq : y = z <;> simp [target,eq]
    rw [singleton]
    exact isOpen_compl_singleton.preimage
      ((WeakDual.eval_continuous f).comp (continuous_subtype_val.comp H.continuous))
  haveI : Finite (Beta X) := finite_of_compact_of_discrete
  exact Finite.of_injective eta etaEmbedding.injective
abbrev ReflexiveBoundedFunctionsForceFiniteness := @p361_l62

theorem p354_l87 [SeparableSpace (X →ᵇ ℝ)] : CompactSpace X := by
  obtain ⟨_,embedding,_⟩ := p386_l47 (X := X)
  haveI := (problem_12_4_116_b (E := X →ᵇ ℝ)).2
  haveI := embedding.metrizableSpace
  exact corollary_8_3_1
abbrev SeparableBoundedRealFunctionsForceCompactness := @p354_l87

theorem p369_l71 [SeparableSpace (X →ᵇ ℝ)] : MetrizableSpace X := by
  obtain ⟨_,embedding,_⟩ := p386_l47 (X := X)
  haveI := (problem_12_4_116_b (E := X →ᵇ ℝ)).2
  exact (embedding.comp etaEmbedding).metrizableSpace
abbrev SeparableBoundedRealFunctionsForceMetrizability := @p369_l71

theorem p379_l62 {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [SeparableSpace (WeakSpace ℝ E)] : SeparableSpace E := by
  obtain ⟨sample,few,dense⟩ := exists_countable_dense (WeakSpace ℝ E)
  let original := (toWeakSpace ℝ E).symm '' sample
  let span := Submodule.span ℝ original
  have contained : sample ⊆ toWeakSpace ℝ E '' (span : Set E) := by
    intro x member
    exact ⟨_,Submodule.subset_span (mem_image_of_mem _ member),
      (toWeakSpace ℝ E).apply_symm_apply x⟩
  have denseSpan : Dense (span : Set E) := by
    intro x
    have near := (dense.mono contained) (toWeakSpace ℝ E x)
    rw [← span.convex.toWeakSpace_closure ℝ] at near
    obtain ⟨point,inside,same⟩ := near
    exact (toWeakSpace ℝ E).injective same ▸ inside
  exact denseSpan.isSeparable_iff.mp (few.image (toWeakSpace ℝ E).symm).isSeparable.span
abbrev WeakSeparabilityImpliesSeparabilityForLocallyConvexSpaces := @p379_l62

theorem p387_l22 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (large : ¬ SeparableSpace E) : ¬ SeparableSpace (WeakSpace ℝ E) :=
  fun _ => large p379_l62
abbrev NonseparableBanachSpaceRemainsWeaklyNonseparable := @p387_l22

end Wilansky.TopologyForAnalysis.Appendix
