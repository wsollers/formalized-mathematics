import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.EuclideanSpaces
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Perfect
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Function.LpSpace.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
open Filter Topology

def definition_2_15 {X : Type*} (d : X → X → ℝ) : Prop :=
  (∀ p q, p ≠ q → 0 < d p q) ∧ (∀ p, d p p = 0) ∧
  (∀ p q, d p q = d q p) ∧ ∀ p q r, d p q ≤ d p r + d r q
abbrev DistanceFunctionAxioms := @definition_2_15

theorem metric_distance_axioms (X : Type*) [MetricSpace X] : definition_2_15 (dist : X → X → ℝ) :=
  ⟨fun _ _ h => dist_pos.mpr h,dist_self,dist_comm,fun p q r => dist_triangle p r q⟩
abbrev MetricSpaceDistanceSatisfiesSourceAxioms := @metric_distance_axioms

@[reducible] def metric_space_from_source_axioms {X : Type*} (d : X → X → ℝ) (h : definition_2_15 d) : MetricSpace X where
  dist := d
  dist_self := h.2.1
  dist_comm := h.2.2.1
  dist_triangle := fun p q r => h.2.2.2 p r q
  eq_of_dist_eq_zero := by
    intro p q hpq
    by_contra hn
    have := h.1 p q hn
    linarith
abbrev MetricSpaceFromDistanceAxioms := @metric_space_from_source_axioms

theorem example_2_16_euclidean {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    dist x y = ‖x-y‖ := dist_eq_norm _ _
abbrev EuclideanDistanceFormula := @example_2_16_euclidean

@[reducible] def example_2_16_subspace {X : Type*} [MetricSpace X] (Y : Set X) : MetricSpace Y := inferInstance
abbrev SubsetInheritsMetric := @example_2_16_subspace

theorem subspace_distance {X : Type*} [MetricSpace X] (Y : Set X) (p q : Y) :
    dist p q = dist p.val q.val := rfl
abbrev SubsetDistanceIsAmbientDistance := @subspace_distance

def definition_2_17_segment (a b : ℝ) : Set ℝ := Set.Ioo a b
abbrev OpenRealSegment := @definition_2_17_segment

def definition_2_17_interval (a b : ℝ) : Set ℝ := Set.Icc a b
abbrev ClosedRealInterval := @definition_2_17_interval

def definition_2_17_half_open_right (a b : ℝ) : Set ℝ := Set.Ico a b
abbrev RightOpenRealInterval := @definition_2_17_half_open_right

def definition_2_17_half_open_left (a b : ℝ) : Set ℝ := Set.Ioc a b
abbrev LeftOpenRealInterval := @definition_2_17_half_open_left

def definition_2_17_cell {k : ℕ} (a b : Fin k → ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {x | ∀ i, a i ≤ x i ∧ x i ≤ b i}
abbrev ClosedEuclideanCell := @definition_2_17_cell

def definition_2_17_open_ball {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) (r : ℝ) := Metric.ball x r
abbrev OpenEuclideanBall := @definition_2_17_open_ball

def definition_2_17_closed_ball {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) (r : ℝ) := Metric.closedBall x r
abbrev ClosedEuclideanBall := @definition_2_17_closed_ball

def definition_2_17_convex {k : ℕ} (E : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, ∀ t : ℝ, 0 < t → t < 1 → t • x + (1-t) • y ∈ E
abbrev ConvexByStrictConvexCombinations := @definition_2_17_convex

theorem helper_convex_iff {k : ℕ} (E : Set (EuclideanSpace ℝ (Fin k))) :
    definition_2_17_convex E ↔ Convex ℝ E := by
  rw [convex_iff_forall_pos]
  constructor
  · intro h x hx y hy a b ha hb hab
    have he : b=1-a := by linarith
    rw [he]; exact h x hx y hy a ha (by linarith)
  · intro h x hx y hy t ht ht1
    exact h hx hy ht (by linarith) (by ring)
abbrev SourceConvexityAgreesWithMathlib := @helper_convex_iff

theorem open_balls_convex {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) (r : ℝ) :
    definition_2_17_convex (definition_2_17_open_ball x r) :=
  (helper_convex_iff _).mpr (convex_ball x r)
abbrev OpenBallsAreConvex := @open_balls_convex

theorem closed_balls_convex {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) (r : ℝ) :
    definition_2_17_convex (definition_2_17_closed_ball x r) :=
  (helper_convex_iff _).mpr (convex_closedBall x r)
abbrev ClosedBallsAreConvex := @closed_balls_convex

theorem cells_convex {k : ℕ} (a b : Fin k → ℝ) : definition_2_17_convex (definition_2_17_cell a b) := by
  intro x hx y hy t ht ht1 i
  change a i ≤ t*x i+(1-t)*y i ∧ t*x i+(1-t)*y i ≤ b i
  obtain ⟨hx1,hx2⟩ := hx i
  obtain ⟨hy1,hy2⟩ := hy i
  constructor <;> nlinarith
abbrev EuclideanCellsAreConvex := @cells_convex

def definition_2_18a {X : Type*} [MetricSpace X] (p : X) (r : ℝ) : Set X := Metric.ball p r
abbrev MetricNeighborhoodBall := @definition_2_18a

def definition_2_18b {X : Type*} [MetricSpace X] (E : Set X) (p : X) : Prop :=
  ∀ r > 0, ∃ q ∈ E, q ≠ p ∧ dist p q < r
abbrev LimitPoint := @definition_2_18b

def definition_2_18c {X : Type*} [MetricSpace X] (E : Set X) (p : X) : Prop :=
  p ∈ E ∧ ¬definition_2_18b E p
abbrev IsolatedPoint := @definition_2_18c

def definition_2_18d {X : Type*} [MetricSpace X] (E : Set X) : Prop :=
  ∀ p, definition_2_18b E p → p ∈ E
abbrev ClosedByContainingLimitPoints := @definition_2_18d

def definition_2_18e {X : Type*} [MetricSpace X] (E : Set X) (p : X) : Prop :=
  ∃ r > 0, Metric.ball p r ⊆ E
abbrev InteriorPoint := @definition_2_18e

def definition_2_18f {X : Type*} [MetricSpace X] (E : Set X) : Prop := ∀ p ∈ E, definition_2_18e E p
abbrev OpenByInteriorPoints := @definition_2_18f

def definition_2_18g {X : Type*} (E : Set X) : Set X := Eᶜ
abbrev ComplementInAmbientSpace := @definition_2_18g

def definition_2_18h {X : Type*} [MetricSpace X] (E : Set X) : Prop :=
  definition_2_18d E ∧ ∀ p ∈ E, definition_2_18b E p
abbrev PerfectSet := @definition_2_18h

def definition_2_18i {X : Type*} [MetricSpace X] (E : Set X) : Prop :=
  ∃ M : ℝ, ∃ q : X, ∀ p ∈ E, dist p q < M
abbrev BoundedByDistanceFromCenter := @definition_2_18i

def definition_2_18j {X : Type*} [MetricSpace X] (E : Set X) : Prop :=
  ∀ p, definition_2_18b E p ∨ p ∈ E
abbrev DenseByLimitPointsAndMembers := @definition_2_18j

theorem helper_limit_point_iff {X : Type*} [MetricSpace X] (E : Set X) (p : X) :
    definition_2_18b E p ↔ AccPt p (𝓟 E) := by
  rw [accPt_iff_nhds]
  constructor
  · intro h U hU
    obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨q,hq,hqp,hqr⟩ := h r hr
    exact ⟨q,⟨hrU (by simpa [Metric.mem_ball,dist_comm] using hqr),hq⟩,hqp⟩
  · intro h r hr
    obtain ⟨q,⟨hqr,hq⟩,hqp⟩ := h (Metric.ball p r) (Metric.ball_mem_nhds p hr)
    exact ⟨q,hq,hqp,by simpa [Metric.mem_ball,dist_comm] using hqr⟩
abbrev SourceLimitPointAgreesWithAccumulationPoint := @helper_limit_point_iff

theorem helper_closed_iff {X : Type*} [MetricSpace X] (E : Set X) :
    definition_2_18d E ↔ IsClosed E := by
  simp only [definition_2_18d,helper_limit_point_iff,isClosed_iff_accPt]
abbrev SourceClosednessAgreesWithMathlib := @helper_closed_iff

theorem helper_open_iff {X : Type*} [MetricSpace X] (E : Set X) :
    definition_2_18f E ↔ IsOpen E := Metric.isOpen_iff.symm
abbrev SourceOpennessAgreesWithMathlib := @helper_open_iff

theorem helper_interior_iff {X : Type*} [MetricSpace X] (E : Set X) (p : X) :
    definition_2_18e E p ↔ p ∈ interior E := by
  rw [mem_interior_iff_mem_nhds,Metric.mem_nhds_iff]; rfl
abbrev SourceInteriorPointAgreesWithMathlib := @helper_interior_iff

theorem helper_perfect_iff {X : Type*} [MetricSpace X] (E : Set X) :
    definition_2_18h E ↔ Perfect E := by
  simp only [definition_2_18h,helper_closed_iff,helper_limit_point_iff,perfect_def,Preperfect]
abbrev SourcePerfectnessAgreesWithMathlib := @helper_perfect_iff

theorem helper_bounded_iff {X : Type*} [MetricSpace X] [Nonempty X] (E : Set X) :
    definition_2_18i E ↔ Bornology.IsBounded E := by
  constructor
  · rintro ⟨M,q,h⟩; exact Metric.isBounded_ball.subset h
  · intro h
    obtain ⟨q⟩ := ‹Nonempty X›
    obtain ⟨r,_,hr⟩ := h.subset_ball_lt 0 q
    exact ⟨r,q,hr⟩
abbrev SourceBoundednessAgreesInNonemptyAmbientSpace := @helper_bounded_iff

theorem helper_dense_iff {X : Type*} [MetricSpace X] (E : Set X) :
    definition_2_18j E ↔ Dense E := by
  simp only [definition_2_18j,helper_limit_point_iff,Dense,mem_closure_iff_clusterPt,clusterPt_principal,or_comm]
abbrev SourceDensityAgreesWithMathlib := @helper_dense_iff

theorem theorem_2_19 {X : Type*} [MetricSpace X] (p : X) (r : ℝ) :
    definition_2_18f (definition_2_18a p r) := (helper_open_iff _).mpr Metric.isOpen_ball
abbrev EveryMetricNeighborhoodIsOpen := @theorem_2_19

theorem theorem_2_19_radius {X : Type*} [MetricSpace X] (p q : X) (r : ℝ) (hq : dist p q < r) :
    0 < r-dist p q ∧ Metric.ball q (r-dist p q) ⊆ Metric.ball p r := by
  refine ⟨sub_pos.mpr hq,?_⟩
  intro s hs
  have ht := dist_triangle p q s
  have hh : dist q s < r-dist p q := by simpa [Metric.mem_ball,dist_comm] using hs
  have : dist p s < r := by linarith
  simpa [Metric.mem_ball,dist_comm] using this
abbrev ExplicitInteriorRadiusInsideNeighborhood := @theorem_2_19_radius

theorem theorem_2_20 {X : Type*} [MetricSpace X] (E : Set X) (p : X)
    (hp : definition_2_18b E p) (r : ℝ) (hr : 0 < r) :
    (Metric.ball p r ∩ E).Infinite :=
  Set.Infinite.of_accPt (((helper_limit_point_iff E p).mp hp).nhds_inter (Metric.ball_mem_nhds p hr))
abbrev EveryLimitPointNeighborhoodMeetsInfinitelyManyPoints := @theorem_2_20

theorem corollary_2_20 {X : Type*} [MetricSpace X] (E : Set X) (hE : E.Finite) (p : X) :
    ¬definition_2_18b E p := by
  intro hp
  exact Set.Infinite.of_accPt ((helper_limit_point_iff E p).mp hp) hE
abbrev FiniteSetsHaveNoLimitPoints := @corollary_2_20

theorem real_neighborhood_is_segment (p r : ℝ) :
    Metric.ball p r = Set.Ioo (p-r) (p+r) := Real.ball_eq_Ioo _ _
abbrev RealNeighborhoodsAreOpenSegments := @real_neighborhood_is_segment

theorem complex_neighborhood_is_disk (p : ℂ) (r : ℝ) :
    Metric.ball p r = {q | ‖q-p‖ < r} := by ext q; rw [Metric.mem_ball,dist_eq_norm]; rfl
abbrev PlaneNeighborhoodsAreOpenDisks := @complex_neighborhood_is_disk

theorem finite_positive_minimum (s : Finset ℝ) (hs : s.Nonempty)
    (hpos : ∀ x ∈ s, 0 < x) : 0 < s.min' hs := hpos _ (s.min'_mem hs)
abbrev MinimumOfNonemptyFinitePositiveSetIsPositive := @finite_positive_minimum

@[reducible] noncomputable def example_2_16_continuous_functions (K : Type*) [MetricSpace K] :
    MetricSpace (BoundedContinuousFunction K ℂ) := inferInstance
noncomputable abbrev BoundedContinuousComplexFunctionsFormMetricSpace := @example_2_16_continuous_functions

@[reducible] noncomputable def example_2_16_square_integrable (X : Type*) [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) : MetricSpace (MeasureTheory.Lp ℂ 2 μ) := inferInstance
noncomputable abbrev SquareIntegrableClassesFormMetricSpace := @example_2_16_square_integrable

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
