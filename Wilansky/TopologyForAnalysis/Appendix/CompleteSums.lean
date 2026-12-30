import Wilansky.TopologyForAnalysis.Chapter03.ArithmeticExamples
import Wilansky.TopologyForAnalysis.Chapter08.NaturalRemainder
import Wilansky.TopologyForAnalysis.Chapter08.Retracts
import Wilansky.TopologyForAnalysis.Chapter08.ZeroFamilies
import Wilansky.TopologyForAnalysis.Chapter09.Transfers
import Wilansky.TopologyForAnalysis.Chapter11.Initial
import Wilansky.TopologyForAnalysis.Chapter11.RealTests
import Wilansky.TopologyForAnalysis.Chapter12.Products
import Wilansky.TopologyForAnalysis.Chapter13.UniformTests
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

theorem p356_l74 : ∃ u : UniformSpace ℝ,
    @SecondCountableTopology ℝ u.toTopologicalSpace ∧
    @SequentialCompleteness ℝ u ∧ ¬ @CompleteSpace ℝ u := by
  obtain ⟨same,sequential,incomplete⟩ := problem_11_4_2_c
  exact ⟨BetaUniformity ℝ,by rw [same]; exact Chapter05.p095_l47,sequential,incomplete⟩
abbrev SecondCountableSequentiallyCompleteButIncomplete := p356_l74

-- On a pseudofinite space compact tests see only finitely many values.
-- Interpolate the characteristic function of the added point on each test.
theorem p356_l75 : ∃ (X : Type) (_ : TopologicalSpace X),
    T35Space X ∧ Realcompact X ∧ ¬ CompleteSpace C(X,ℝ) := by
  classical
  obtain ⟨z,outside⟩ := betaNatOutside
  let X := ↥(AddedNaturalPoint z)
  haveI : Countable X := (problem_8_3_103_count z).to_subtype
  refine ⟨X,inferInstance,inferInstance,theorem_8_6_3,fun complete => ?_⟩
  let p : X := added z
  let h (x : X) : ℝ := if x = p then 1 else 0
  have interpolate (S : Finset X) : ∃ f : C(X,ℝ), ∀ x ∈ S, f x = h x := by
    obtain ⟨f,zero,one,_⟩ := problem_8_3_5 (S.erase p).finite_toSet.isClosed
      (isCompact_singleton (x := p)) (disjoint_singleton_right.mpr (by simp))
    refine ⟨f,fun x member => ?_⟩
    by_cases same : x = p
    · rw [show h x = 1 from if_pos same]
      exact one same
    · rw [show h x = 0 from if_neg same]
      exact zero (Finset.mem_erase.mpr ⟨same,member⟩)
  choose f agrees using interpolate
  -- Finite subsets ordered by inclusion direct this net.
  have small : CauchySeq f := by
    apply cauchySeq_iff_tendsto.mpr
    intro U entourage
    obtain ⟨K,V,compact,near,inside⟩ :=
      (ContinuousMap.mem_compactConvergence_entourage_iff _).mp entourage
    have finite := problem_8_3_103_b outside K compact
    change ∀ᶠ pair : Finset X × Finset X in atTop, (f pair.1,f pair.2) ∈ U
    refine eventually_atTop.mpr ⟨(finite.toFinset,finite.toFinset),fun pair larger => ?_⟩
    apply inside
    intro x member
    have hit := finite.mem_toFinset.mpr member
    change (f pair.1 x,f pair.2 x) ∈ V
    rw [agrees _ x (larger.1 hit),agrees _ x (larger.2 hit)]
    exact refl_mem_uniformity near
  obtain ⟨g,limit⟩ : ∃ g, Tendsto f atTop (𝓝 g) := complete.complete small
  have values (x : X) : g x = h x := by
    apply tendsto_nhds_unique (((continuous_eval_const x).tendsto g).comp limit)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({x} : Finset X)] with S large
    exact (agrees S x (large (Finset.mem_singleton_self _))).symm
  have dense : DenseRange (naturalIn z) := liftDense (subset_insert z _) etaDense
  have vanish : ⇑g = fun _ => (0 : ℝ) := by
    apply dense.equalizer g.continuous continuous_const
    funext n
    have different : naturalIn z n ≠ p := fun same => outside ⟨n,congrArg Subtype.val same⟩
    exact (values _).trans (if_neg different)
  have atPoint : g p = 1 := (values p).trans (if_pos rfl)
  exact zero_ne_one ((congrFun vanish p).symm.trans atPoint)
abbrev RealcompactSourceWithIncompleteCompactOpenSpace := p356_l75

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
