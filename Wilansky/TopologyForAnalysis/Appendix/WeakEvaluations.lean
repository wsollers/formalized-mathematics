import Wilansky.TopologyForAnalysis.Chapter08.Remainders
import Wilansky.TopologyForAnalysis.Chapter12.Duality
import Wilansky.TopologyForAnalysis.Chapter12.VectorExamples
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Topology.Algebra.Module.Basic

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
