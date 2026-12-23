import OSearcoid.MetricSpaces.Chapter10.Subsets
import OSearcoid.MetricSpaces.Chapter08.Infinity
import OSearcoid.MetricSpaces.Chapter07.SequenceGeometry
import Mathlib.Topology.ContinuousMap.Bounded.Basic

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter10

open Set Filter Metric Chapter01 Chapter07 Chapter08
open scoped Topology ENNReal BoundedContinuousFunction
variable {D Y : Type*} [Nonempty D] [MetricSpace Y]

theorem p190_l08 {sequence : ℕ → BMap D Y} (cauchy : CauchySeq sequence) (x : D) :
    CauchySeq (fun n => (sequence n).val x) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε positive
  obtain ⟨N, near⟩ := Metric.cauchySeq_iff.mp cauchy ε positive
  exact ⟨N, fun i hi j hj => (evalGap _ _ x).trans_lt (near i hi j hj)⟩
abbrev EvaluationPreservesCauchySequencesInSupremumDistance := @p190_l08

theorem p190_l12 {sequence : ℕ → BMap D Y} (cauchy : CauchySeq sequence)
    {limit : D → Y} (pointwise : PointwiseLimit (fun n => (sequence n).val) limit) :
    ∃ bounded : BoundedFunction limit,
      Tendsto sequence atTop (𝓝 (⟨limit,bounded⟩ : BMap D Y)) := by
  refine ⟨theorem_7_7_4 cauchy.isBounded_range pointwise, Metric.tendsto_nhds.mpr ?_⟩
  intro ε positive
  obtain ⟨N, near⟩ := Metric.cauchySeq_iff.mp cauchy _ (half_pos positive)
  refine eventually_atTop.mpr ⟨N, fun i hi => lt_of_le_of_lt ?_ (half_lt_self positive)⟩
  change discrepancy (sequence i).val limit ≤ ε/2
  apply ciSup_le
  intro x
  exact le_of_tendsto (tendsto_const_nhds.dist (pointwise x))
    (eventually_atTop.mpr ⟨N, fun j hj => (evalGap (sequence i) (sequence j) x).trans
      (near i hi j hj).le⟩)
abbrev PointwiseLimitOfUniformlyCauchyBoundedMapsIsTheMetricLimit := @p190_l12

def constantMap (D : Type*) (y : Y) : BMap D Y :=
  ⟨fun _ => y, (Bornology.isBounded_singleton (x := y)).subset (by rintro _ ⟨_,rfl⟩; rfl)⟩

theorem p190_l24 (f : BMap D Y) (x y : D) (distinct : f.val x ≠ f.val y) :
    Disjoint (ball f (dist (f.val x) (f.val y) / 3)) (range (constantMap D)) := by
  apply disjoint_left.mpr
  rintro _ near ⟨value,rfl⟩
  have control (t : D) : dist value (f.val t) < dist (f.val x) (f.val y) / 3 :=
    (evalGap (constantMap D value) f t).trans_lt near
  linarith [dist_triangle_left (f.val x) (f.val y) value, control x, control y, dist_pos.mpr distinct]
abbrev OneThirdOutputSeparationExcludesEveryConstant := @p190_l24

theorem p190_l26 (D Y : Type*) [Nonempty D] [MetricSpace Y] :
    IsClosed (range (constantMap D (Y := Y))) ∧ Isometry (constantMap D (Y := Y)) := by
  constructor
  · apply isClosed_of_closure_subset
    intro f limit
    let x := Classical.arbitrary D
    refine ⟨f.val x, Subtype.ext (funext fun y => ?_)⟩
    change f.val x = f.val y
    by_contra different
    obtain ⟨g, member, near⟩ := Metric.mem_closure_iff.mp limit _
      (div_pos (dist_pos.mpr different) (by norm_num : (0:ℝ) < 3))
    exact disjoint_left.mp (p190_l24 f x y different)
      (mem_ball.mpr ((dist_comm _ _).trans_lt near)) member
  apply Isometry.of_dist_eq
  intro a b
  change (⨆ _ : D, dist a b) = dist a b
  simp
abbrev ConstantsAreAClosedIsometricCodomainCopy := p190_l26

theorem theorem_10_8_1 (D Y : Type*) [Nonempty D] [MetricSpace Y] :
    CompleteSpace (BMap D Y) ↔ CompleteSpace Y := by
  constructor
  · intro complete
    exact (p183_l33 (p190_l26 D Y).2).mpr (p190_l26 D Y).1.isComplete
  intro complete
  apply Metric.complete_of_cauchySeq_tendsto
  intro sequence cauchy
  choose limit converges using fun x => cauchySeq_tendsto_of_complete (p190_l08 cauchy x)
  obtain ⟨bounded, uniform⟩ := p190_l12 cauchy (limit := limit) converges
  exact ⟨⟨limit,bounded⟩, uniform⟩
abbrev BoundedFunctionCompletenessIsCodomainCompleteness := theorem_10_8_1

theorem example_10_8_2 (D : Type*) [Nonempty D] :
    CompleteSpace (BMap D ℝ) ∧ CompleteSpace (BMap D ℂ) :=
  ⟨(theorem_10_8_1 D ℝ).mpr inferInstance, (theorem_10_8_1 D ℂ).mpr inferInstance⟩
abbrev RealAndComplexBoundedMapsAreComplete := example_10_8_2

theorem example_10_8_2_sequences :
    CompleteSpace BoundedSequences ∧ CompleteSpace (lp (fun _ : ℕ => ℂ) ∞) :=
  ⟨inferInstance,inferInstance⟩
abbrev BothScalarSupremumSequenceSpacesAreComplete := example_10_8_2_sequences

theorem example_10_8_3 (X Y : Type*) [MetricSpace X] [Nonempty X] [MetricSpace Y]
    [CompleteSpace Y] : CompleteSpace (ContinuousPart X Y) := by
  letI := (theorem_10_8_1 X Y).mpr inferInstance
  exact corollary_8_9_3.isComplete.completeSpace_coe
abbrev BoundedContinuousMapsIntoCompleteSpacesAreComplete := example_10_8_3

theorem p190_l36 (X Y : Type*) [MetricSpace X] [MetricSpace Y] [CompleteSpace Y] :
    CompleteSpace (X →ᵇ Y) := inferInstance
abbrev BoundedContinuousMapCompletenessAlsoAllowsTheEmptyDomain := p190_l36

theorem p191_l05 (X : Type*) [MetricSpace X] [Nonempty X] :
    CompleteSpace (ContinuousPart X ℝ) ∧ CompleteSpace (ContinuousPart X ℂ) :=
  ⟨example_10_8_3 _ _, example_10_8_3 _ _⟩
abbrev RealAndComplexBoundedContinuousMapsAreComplete := p191_l05

theorem exercise_10_2 (X : Type*) [MetricSpace X] [CompleteSpace X] :
    CompleteSpace (Convergent X) := by
  letI : MetricSpace CountingWithInfinity := example_1_1_12.2.1.toSpace
  exact (corollary_8_10_2 X).completeSpace_iff.mpr (example_10_8_3 _ _)
abbrev ConvergentSequencesInAnyCompleteMetricSpaceAreComplete := exercise_10_2

def asSequence (x : BoundedSequences) : BMap ℕ ℝ := ⟨x, (example_7_4_4 x x).1⟩

theorem asSequenceIsometry : Isometry asSequence := by
  apply Isometry.of_dist_eq
  intro x y
  exact (example_7_4_3 (asSequence x) (asSequence y)).trans (example_7_4_4 x y).2.2.symm

theorem question_10_8_4 :
    IsClosed (definition_7_6_2_c ℝ) ∧ CompleteSpace (definition_7_6_2_c ℝ) := by
  have closed : IsClosed {x : BMap ℕ ℝ | ∃ z, Tendsto x.val atTop (𝓝 z)} :=
    (completeSpace_coe_iff_isComplete.mp (exercise_10_2 ℝ)).isClosed
  have pull : IsClosed (definition_7_6_2_c ℝ) := closed.preimage asSequenceIsometry.continuous
  exact ⟨pull,pull.isComplete.completeSpace_coe⟩
abbrev ConvergentRealSequencesAreClosedInBoundedSequencesAndComplete := question_10_8_4

theorem p304_l17 {x a : BoundedSequences} {z : ℝ} (limit : Tendsto (fun n => x n) atTop (𝓝 z))
    (null : a ∈ definition_7_6_2_zero ℝ) : |z| ≤ dist x a := by
  have zero : Tendsto (fun n => a n) atTop (𝓝 0) := null
  rw [← Real.norm_eq_abs, ← dist_zero_right, ← asSequenceIsometry.dist_eq]
  exact le_of_tendsto (limit.dist zero) (Eventually.of_forall (evalGap (asSequence x) (asSequence a)))
abbrev DistanceFromANullSequenceDominatesTheAbsoluteLimit := @p304_l17

theorem p304_l18 {x a : BoundedSequences} {z : ℝ} (limit : Tendsto (fun n => x n) atTop (𝓝 z))
    (nonzero : z ≠ 0) (null : a ∈ definition_7_6_2_zero ℝ) :
    ∃ k, 2*|z|/3 < |x k| ∧ |a k| < |z|/3 ∧ |z|/3 ≤ |x k - a k| := by
  have zero : Tendsto (fun n => a n) atTop (𝓝 0) := null
  have large := limit.abs.eventually (lt_mem_nhds (show 2*|z|/3 < |z| by linarith [abs_pos.mpr nonzero]))
  have small := zero.abs.eventually (gt_mem_nhds
    (show |(0:ℝ)| < |z|/3 by rw [abs_zero]; exact div_pos (abs_pos.mpr nonzero) (by norm_num)))
  obtain ⟨k,first,second⟩ := (large.and small).exists
  exact ⟨k,first,second,by linarith [(le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub (x k) (a k))]⟩
abbrev OneCoordinateSeparatesANonzeroLimitFromANullSequence := @p304_l18

def nullPart : Set (definition_7_6_2_c ℝ) := {x | x.val ∈ definition_7_6_2_zero ℝ}

theorem p304_l20 (x : definition_7_6_2_c ℝ) {z : ℝ}
    (limit : Tendsto (fun n => x.val n) atTop (𝓝 z)) : |z| ≤ infDist x nullPart := by
  have zero : (0 : BoundedSequences) ∈ definition_7_6_2_zero ℝ := tendsto_const_nhds
  exact (le_infDist (show nullPart.Nonempty from ⟨⟨0,0,zero⟩,zero⟩)).mpr
    (fun _ null => p304_l17 limit null)
abbrev AbsoluteLimitBoundsDistanceToTheNullSubspaceFromBelow := @p304_l20

theorem exercise_10_5_closed : IsClosed nullPart := by
  apply isClosed_of_closure_subset
  intro x member
  obtain ⟨limit, converges⟩ := x.property
  have zero : limit = 0 := by
    by_contra nonzero
    obtain ⟨a, null, near⟩ := Metric.mem_closure_iff.mp member _ (abs_pos.mpr nonzero)
    exact near.not_ge (p304_l17 converges null)
  rw [zero] at converges
  exact converges
abbrev NullSequencesAreClosedAmongConvergentSequences := exercise_10_5_closed

theorem exercise_10_5_complete : CompleteSpace nullPart := by
  letI := question_10_8_4.2
  exact exercise_10_5_closed.isComplete.completeSpace_coe
abbrev NullSequencesWithTheInducedMetricAreComplete := exercise_10_5_complete

theorem example_10_8_5 : CompleteSpace (definition_7_6_2_zero ℝ) := by
  let identify : nullPart ≃ᵢ (definition_7_6_2_zero ℝ) :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,0,x.property⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := fun _ _ => rfl }
  exact identify.completeSpace_iff.mp exercise_10_5_complete
abbrev NullRealSequencesAreCompleteWithSupremumDistance := example_10_8_5

end OSearcoid.MetricSpaces.Chapter10
