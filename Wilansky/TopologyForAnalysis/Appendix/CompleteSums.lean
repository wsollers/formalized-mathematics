import Wilansky.TopologyForAnalysis.Chapter03.ArithmeticExamples
import Wilansky.TopologyForAnalysis.Chapter08.Retracts
import Wilansky.TopologyForAnalysis.Chapter09.Transfers
import Wilansky.TopologyForAnalysis.Chapter11.Initial
import Wilansky.TopologyForAnalysis.Chapter12.Products
import Mathlib.Topology.Algebra.GroupCompletion

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology UniformSpace Chapter02 Chapter03 Chapter04 Chapter08 Chapter09 Chapter11
open scoped Pointwise

theorem p356_l07 {M : Type*} [PseudoMetricSpace M]
    (uniform : ∀ f : C(M,ℝ), f ∈ BoundedContinuousFunctions M → UniformContinuous f) :
    CompleteSpace M :=
  problem_9_1_114 (problem_8_5_116_bounded uniform)
abbrev BoundedUniformTestsForceSemimetricCompleteness := @p356_l07

-- Only the additive uniform group of the vector space is needed.
theorem p356_l12 {E : Type*} [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
    {A K : Set E} (complete : IsComplete A) (compact : IsCompact K) : IsComplete (A + K) := by
  let e : E → Completion E := (↑)
  have inducing : IsUniformInducing e := Completion.isUniformInducing_coe E
  have closed : IsClosed (e '' A) := (inducing.isComplete_iff.mpr complete).isClosed
  have sum : e '' (A + K) = e '' A + e '' K := by
    ext z
    constructor
    · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
      exact ⟨_,mem_image_of_mem e hx,_,mem_image_of_mem e hy,(Completion.coe_add x y).symm⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨x+y,⟨x,hx,y,hy,rfl⟩,Completion.coe_add x y⟩
  apply inducing.isComplete_iff.mp
  rw [sum]
  exact (closed.add_right_of_isCompact (compact.image (Completion.continuous_coe E))).isComplete
abbrev CompletePlusCompactIsComplete := @p356_l12

theorem p356_l77 : ∃ A B : Set ℝ, IsComplete A ∧ IsComplete B ∧ ¬ IsComplete (A+B) := by
  obtain ⟨A,B,left,right,different⟩ := Chapter12.problem_12_1_22
  refine ⟨A,B,left.isComplete,right.isComplete,fun complete => different ?_⟩
  rw [left.closure_eq,right.closure_eq,complete.isClosed.closure_eq]
abbrev CompleteRealSummandsWithIncompleteSum := p356_l77

private theorem pulledComplete {A : Type*} (f : A → ℝ) (onto : Function.Surjective f) :
    @CompleteSpace A (WeakUniformity f) := by
  letI : UniformSpace A := WeakUniformity f
  have inducing : IsUniformInducing f := ⟨rfl⟩
  exact (inducing.completeSpace_congr onto).mpr inferInstance

private theorem closedPair {A : Type*} (f g : A → ℝ)
    (complete : @CompleteSpace A (WeakUniformity f ⊓ WeakUniformity g)) :
    IsClosed (range fun a => (f a,g a)) := by
  letI : UniformSpace A := WeakUniformity f ⊓ WeakUniformity g
  have inducing : IsUniformInducing (fun a => (f a,g a)) := by
    constructor
    rw [uniformity_prod,Filter.comap_inf,Filter.comap_comap,Filter.comap_comap]
    rfl
  exact ((completeSpace_iff_isComplete_range inducing).mp complete).isClosed

theorem p356_l79 : ∃ u v : UniformSpace ℝ, @CompleteSpace ℝ u ∧ @CompleteSpace ℝ v ∧
    ¬ @CompleteSpace ℝ (u ⊓ v) := by
  classical
  let swap := Equiv.swap (0 : ℝ) 1
  refine ⟨WeakUniformity (id : ℝ → ℝ),WeakUniformity swap,
    pulledComplete id Function.surjective_id,pulledComplete swap swap.surjective,fun complete => ?_⟩
  have closed := closedPair id swap complete
  -- The diagonal points approach (0,0), but the graph contains (0,1) instead.
  have limit : Tendsto (fun n : ℕ => (reciprocal n,reciprocal n)) atTop (𝓝 (0,0)) :=
    reciprocalLimit.prodMk_nhds reciprocalLimit
  have member : (0,0) ∈ range (fun x : ℝ => (id x,swap x)) := by
    apply closed.mem_of_tendsto limit
    filter_upwards [eventually_gt_atTop 0] with n positive
    have below : reciprocal n < 1 := by
      simpa [reciprocal] using reciprocalDecreases positive
    exact ⟨reciprocal n,Prod.ext rfl (Equiv.swap_apply_of_ne_of_ne
      (reciprocalPositive n).ne' below.ne)⟩
  obtain ⟨x,equal⟩ := member
  have zero : x = 0 := congrArg Prod.fst equal
  have also : swap x = 0 := congrArg Prod.snd equal
  simp [zero,swap] at also
abbrev CompleteUniformitiesWithIncompleteJoin := p356_l79

theorem p356_l80 : ∃ u v : UniformSpace ℝ, v < u ∧ @CompleteSpace ℝ u ∧
    ¬ @CompleteSpace ℝ v ∧ v.toTopologicalSpace ≠ u.toTopologicalSpace := by
  obtain ⟨u,w,complete,_,failure⟩ := p356_l79
  refine ⟨u,u ⊓ w,lt_of_le_of_ne inf_le_left (fun same => failure (by rw [same]; exact complete)),
    complete,failure,fun same => ?_⟩
  exact failure (@corollary_11_3_1_a ℝ u (u ⊓ w) inf_le_left same.symm complete)
abbrev StrictUniformRefinementCanLoseCompleteness := p356_l80

end Wilansky.TopologyForAnalysis.Appendix
