import OSearcoid.MetricSpaces.Chapter02.Accumulation
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Order.DenselyOrdered

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter03

open Set Metric Chapter02
open scoped Topology

variable {X : Type*} [MetricSpace X] {S : Set X} {x : X}

abbrev Boundary (S : Set X) := frontier S

theorem definition_3_1_1 (x : X) (S : Set X) :
    x ∈ Boundary S ↔ PointDistance x S = 0 ∧ PointDistance x Sᶜ = 0 := by
  simp only [Boundary, frontier_eq_closure_inter_closure, mem_inter_iff,
    mem_closure_iff_infEDist_zero, PointDistance, definition_2_2_1]
abbrev BoundaryByBothDistances := @definition_3_1_1

theorem p054_l14 (x : X) (S : Set X) :
    x ∈ Boundary S ↔ (x ∈ S → PointDistance x Sᶜ = 0) ∧
      (x ∉ S → PointDistance x S = 0) := by
  rw [definition_3_1_1]
  by_cases inside : x ∈ S
  · simp [inside, p045_l41 inside]
  · simp [inside, p045_l41 (show x ∈ Sᶜ from inside)]
abbrev BoundaryByOppositeSide := @p054_l14

theorem theorem_3_1_2 (S : Set X) : Boundary S = Boundary Sᶜ :=
  (frontier_compl S).symm
abbrev ComplementHasSameBoundary := @theorem_3_1_2

theorem exercise_3_1 {a b : ℝ} (ordered : a < b) : Boundary (Ioo a b) = {a, b} :=
  frontier_Ioo ordered
abbrev OpenIntervalEndpoints := @exercise_3_1

theorem example_3_1_3_bounded {a b : ℝ} (ordered : a < b) :
    Boundary (Ioo a b) = {a, b} ∧ Boundary (Ico a b) = {a, b} ∧
    Boundary (Ioc a b) = {a, b} ∧ Boundary (Icc a b) = {a, b} :=
  ⟨exercise_3_1 ordered, frontier_Ico ordered, frontier_Ioc ordered, frontier_Icc ordered.le⟩
abbrev BoundedIntervalEndpoints := @example_3_1_3_bounded

theorem example_3_1_3_rays (a b : ℝ) :
    Boundary (Ioi a) = {a} ∧ Boundary (Ici a) = {a} ∧
    Boundary (Iio b) = {b} ∧ Boundary (Iic b) = {b} ∧
    Boundary (univ : Set ℝ) = ∅ ∧ Boundary (Icc a a) = {a} :=
  ⟨frontier_Ioi, frontier_Ici, frontier_Iio, frontier_Iic, frontier_univ,
    by simpa using (frontier_Icc (le_refl a))⟩
abbrev RayWholeLineAndPointBoundaries := example_3_1_3_rays

theorem example_3_1_4 {D : Set ℂ} (inner : ball 0 1 ⊆ D) (outer : D ⊆ closedBall 0 1) :
    Boundary D = sphere 0 1 := by
  have fills : closure D = closedBall 0 1 :=
    Subset.antisymm (closure_minimal outer isClosed_closedBall)
      ((closure_ball (0 : ℂ) one_ne_zero).symm.subset.trans (closure_mono inner))
  have core : interior D = ball 0 1 :=
    Subset.antisymm ((interior_mono outer).trans_eq (interior_closedBall _ one_ne_zero))
      (interior_maximal inner isOpen_ball)
  rw [Boundary, frontier, fills, core]
  ext z
  simp only [mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, Metric.mem_sphere, not_lt]
  exact le_antisymm_iff.symm
abbrev AnyUnitDiscHasCircleBoundary := @example_3_1_4

theorem p055_l28 :
    ∃ D : Set ℂ, ball 0 1 ⊆ D ∧ D ⊆ closedBall 0 1 ∧
      (1 : ℂ) ∈ Boundary D ∩ D ∧ (-1 : ℂ) ∈ Boundary D \ D := by
  let D := insert (1 : ℂ) (ball 0 1)
  have inner : ball 0 1 ⊆ D := subset_insert _ _
  have outer : D ⊆ closedBall 0 1 :=
    insert_subset (by simp [Metric.mem_closedBall]) ball_subset_closedBall
  refine ⟨D, inner, outer, ?_⟩
  rw [example_3_1_4 inner outer]
  norm_num [D, Metric.mem_ball, Metric.mem_sphere]
abbrev DiscWithPartialRim := p055_l28

theorem example_3_1_5_real :
    Boundary (Ioc (7 : ℝ) 17) = {7, 17} ∧ (7 : ℝ) ∉ Ioc 7 17 ∧ (17 : ℝ) ∈ Ioc 7 17 :=
  ⟨frontier_Ioc (by norm_num), by norm_num, by norm_num⟩
abbrev HalfOpenSegmentOnLine := example_3_1_5_real

theorem example_3_1_5_complex :
    Boundary (Complex.reProdIm (Ioc 7 17) {0}) = Complex.reProdIm (Icc 7 17) {0} := by
  rw [Boundary, frontier, Complex.closure_reProdIm, Complex.interior_reProdIm,
    closure_Ioc (by norm_num), isClosed_singleton.closure_eq, interior_singleton]
  simp [Complex.reProdIm]
abbrev HalfOpenSegmentInPlane := example_3_1_5_complex

theorem p056_l04 {z : ℂ} (inside : z ∈ ball (0 : ℂ) 1) :
    z ∈ AccumulationPoints (ball (0 : ℂ) 1) ∧ z ∉ Boundary (ball (0 : ℂ) 1) := by
  refine ⟨?_, (mem_interior_iff_notMem_frontier inside).mp (by rwa [isOpen_ball.interior_eq])⟩
  rw [accumulation_eq_derivedSet, mem_derivedSet, accPt_iff_nhds]
  intro U neighborhood
  obtain ⟨w, both, different⟩ := nhdsWithin_neBot.mp (inferInstance : (𝓝[≠] z).NeBot)
    (Filter.inter_mem neighborhood (isOpen_ball.mem_nhds inside))
  exact ⟨w, both, different⟩
abbrev DiscInteriorAccumulatesOffBoundary := @p056_l04

theorem theorem_3_1_6_i (outside : x ∉ S) :
    x ∈ Boundary S ↔ x ∈ AccumulationPoints S := by
  rw [definition_3_1_1, theorem_2_6_4_i outside,
    p045_l41 (show x ∈ Sᶜ from outside), and_true]
abbrev OutsideBoundaryByAccumulation := @theorem_3_1_6_i

theorem theorem_3_1_6_ii (inside : x ∈ S) :
    x ∈ Boundary S ↔ x ∈ AccumulationPoints Sᶜ := by
  rw [theorem_3_1_2]
  exact theorem_3_1_6_i (by simpa using inside)
abbrev InsideBoundaryByComplementAccumulation := @theorem_3_1_6_ii

end OSearcoid.MetricSpaces.Chapter03
