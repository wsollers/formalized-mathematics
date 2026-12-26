import Wilansky.TopologyForAnalysis.Chapter13.CompactMetrization
import Wilansky.TopologyForAnalysis.Chapter08.IntervalTests
import Wilansky.TopologyForAnalysis.Chapter08.Beta
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.UniformConvergence

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter13
open Set Topology TopologicalSpace Filter Chapter08
open scoped Uniformity
variable {X : Type*} [TopologicalSpace X] (S : Set X)

def restrictReal : C(X,ℝ) →ₗ[ℝ] C(S,ℝ) where
  toFun f := f.comp ⟨Subtype.val,continuous_subtype_val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem problem_13_2_107 : Continuous (restrictReal S) :=
  ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtype_val⟩
abbrev CompactOpenRestrictionContinuous := @problem_13_2_107 -- 307:32-34 | Restriction to an arbitrary subspace is continuous for compact-open topologies. | ContinuousMap.continuous_precomp

variable {S} [T35Space X]
theorem problem_13_2_108 (closed : IsClosed S) :
    IsOpenMap (restrictReal S).rangeRestrict := by
  apply IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr
  intro U near
  obtain ⟨⟨K,r⟩,⟨compact,positive⟩,inside⟩ :=
    ((Metric.nhds_basis_ball (x := (0 : ℝ))).nhds_continuousMapConst (X := X)).mem_iff.mp
      (mem_map.mp near)
  let H := (Subtype.val : S → X) ⁻¹' K
  have compactH : IsCompact H := closed.isClosedEmbedding_subtypeVal.isCompact_preimage compact
  have small := ContinuousMap.eventually_mapsTo compactH
    (Metric.isOpen_ball (x := (0 : ℝ)) (ε := r)) (f := (0 : C(S,ℝ)))
    (fun _ _ => Metric.mem_ball_self positive)
  filter_upwards [(continuous_subtype_val (p := fun f => f ∈ (restrictReal S).range)).continuousAt
    (x := 0) small] with h bound
  obtain ⟨f,agrees⟩ := h.property
  let bad := K ∩ {x | r ≤ |f x|}
  have badCompact : IsCompact bad :=
    compact.inter_right (isClosed_le continuous_const f.continuous.abs)
  have away : Disjoint S bad := by
    refine disjoint_left.mpr fun x member hit => ?_
    have hx := bound (show (⟨x,member⟩ : S) ∈ H from hit.1)
    rw [← agrees] at hx
    exact hit.2.not_gt (by simpa [Metric.mem_ball,Real.dist_eq,restrictReal] using hx)
  obtain ⟨u,zero,one,bounds⟩ := problem_8_3_5 closed badCompact away
  let v : C(X,ℝ) := (1-u)*f
  have smallV : MapsTo v K (Metric.ball 0 r) := by
    intro x member
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    change |(1 - u x) * f x| < r
    by_cases large : r ≤ |f x|
    · rw [show u x = 1 from one ⟨member,large⟩]
      simpa using positive
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (bounds x).2)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (bounds x).1))
      (not_le.mp large)
  have same : (restrictReal S).rangeRestrict v = h := by
    apply Subtype.ext
    change restrictReal S v = h.val
    rw [← agrees]
    ext x
    change (1 - u x.val) * f x.val = f x.val
    rw [show u x.val = 0 from zero x.property,sub_zero,one_mul]
  exact same ▸ (show (restrictReal S).rangeRestrict v ∈ U from inside smallV)
abbrev ClosedRestrictionOpenOntoRange := @problem_13_2_108 -- 307:35-50 | Cut off the excessive part of a lift on a compact test without changing its restriction.

theorem problem_13_2_109 (S : Set X) : DenseRange (restrictReal S) := by
  intro h
  apply mem_closure_iff_nhds.mpr
  intro U near
  obtain ⟨V,entourage,inside⟩ := UniformSpace.mem_nhds_iff.mp near
  obtain ⟨K,W,compact,nearW,refines⟩ :=
    (ContinuousMap.mem_compactConvergence_entourage_iff _).mp entourage
  let D := (Subtype.val : S → X) '' K
  have sub : D ⊆ S := by rintro _ ⟨x,_,rfl⟩; exact x.property
  let onD : C(D,ℝ) := ⟨fun x => h ⟨x.val,sub x.property⟩,
    h.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  obtain ⟨f,agrees⟩ := corollary_8_5_1 (compact.image continuous_subtype_val) onD
  refine ⟨restrictReal S f,inside (refines ?_),mem_range_self _⟩
  intro x member
  have eq : restrictReal S f x = h x :=
    congrFun agrees ⟨x.val,mem_image_of_mem Subtype.val member⟩
  change (h x,restrictReal S f x) ∈ W
  rw [eq]
  exact refl_mem_uniformity nearW
abbrev RestrictionsDenseInCompactOpen := @problem_13_2_109 -- 307:51-56 | Extending one compact restriction suffices to meet a prescribed neighborhood.

theorem problem_13_2_110_construction [CompactlyCoherentSpace X] (closed : IsClosed S)
    (obstruction : ¬ CEmbedded (Subtype.val : S → X)) :
    CompleteSpace C(X,ℝ) ∧ IsClosed ((restrictReal S).ker : Set C(X,ℝ)) ∧
    IsQuotientMap (restrictReal S).rangeRestrict ∧ ¬ CompleteSpace (restrictReal S).range := by
  refine ⟨problem_13_2_201,isClosed_eq (problem_13_2_107 S) continuous_const,
    (problem_13_2_108 closed).isQuotientMap ((problem_13_2_107 S).subtype_mk _)
      (by rintro ⟨_,f,rfl⟩; exact ⟨f,rfl⟩),fun complete => ?_⟩
  have isClosedRange : IsClosed (range (restrictReal S)) :=
    (completeSpace_coe_iff_isComplete.mp complete).isClosed
  apply obstruction
  intro h
  obtain ⟨f,equal⟩ := isClosedRange.closure_subset (problem_13_2_109 S h)
  exact ⟨f,congrArg DFunLike.coe equal⟩
abbrev NonnormalRestrictionYieldsIncompleteQuotient := @problem_13_2_110_construction -- 307:57-64 | A nonextendible restriction on a closed set of a Tychonoff k-space produces a proper dense quotient with closed kernel.

private theorem compactOpenUniformAddGroup (A : Type*) [TopologicalSpace A] :
    IsUniformAddGroup C(A,ℝ) := by
  have embedding := ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact (α := A) (β := ℝ)
  refine ⟨embedding.uniformContinuous_iff.mpr ?_⟩
  exact (embedding.uniformContinuous.comp uniformContinuous_fst).sub
    (embedding.uniformContinuous.comp uniformContinuous_snd)

theorem problem_13_2_110 :
    ∃ (E F : Type) (_ : AddCommGroup E) (_ : AddCommGroup F) (_ : Module ℝ E)
      (_ : Module ℝ F) (_ : UniformSpace E) (_ : UniformSpace F)
      (_ : IsUniformAddGroup E) (_ : IsUniformAddGroup F) (_ : ContinuousSMul ℝ E)
      (_ : ContinuousSMul ℝ F) (q : E →ₗ[ℝ] F), CompleteSpace E ∧
        IsClosed (q.ker : Set E) ∧ IsQuotientMap q ∧ ¬ CompleteSpace F := by
  obtain ⟨A,t,regular,coherent,notNormal⟩ : ∃ (A : Type) (_ : TopologicalSpace A)
      (_ : T35Space A) (_ : CompactlyCoherentSpace A), ¬ NormalSpace A := by
    letI : TopologicalSpace ℝ := Chapter02.RightHalfOpenTopology
    letI := Chapter05.example_5_3_1_a
    letI := Chapter06.example_6_7_3_a.1
    exact ⟨ℝ × ℝ,Chapter06.lowerPlane,inferInstance,inferInstance,Chapter06.example_6_7_3_c⟩
  obtain ⟨S,closed,obstruction⟩ : ∃ S : Set A, IsClosed S ∧ ¬ CEmbedded (Subtype.val : S → A) := by
    by_contra! extension
    exact notNormal (problem_8_5_102 extension)
  have witness := problem_13_2_110_construction closed obstruction
  let q := (restrictReal S).rangeRestrict
  haveI := compactOpenUniformAddGroup (↥S)
  exact ⟨C(A,ℝ),↥(restrictReal S).range,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,compactOpenUniformAddGroup A,
    (restrictReal S).range.toAddSubgroup.isUniformAddGroup,inferInstance,inferInstance,
    q,witness.1,isClosed_eq witness.2.2.1.continuous continuous_const,witness.2.2⟩
abbrev CompleteVectorSpaceIncompleteQuotient := problem_13_2_110 -- 307:57-64 | The nonnormal first-countable Sorgenfrey square supplies a closed nonextension set and hence an incomplete quotient.

end Wilansky.TopologyForAnalysis.Chapter13
