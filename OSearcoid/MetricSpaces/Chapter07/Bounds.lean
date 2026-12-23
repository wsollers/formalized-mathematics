import OSearcoid.MetricSpaces.Chapter06.Cauchy
import OSearcoid.MetricSpaces.Chapter02.Diameter
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Bornology.Constructions

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter07

open Set Metric Bornology Filter Chapter01 Chapter02 Chapter04 Chapter06
open scoped Topology
variable {X : Type*} [MetricSpace X] {S T : Set X}

theorem theorem_7_1_1_i : IsBounded S ↔ Diameter S < ⊤ := by
  rcases S.eq_empty_or_nonempty with rfl | inhabited
  · simp [example_2_1_2_empty]
  simp only [diameter_nonempty inhabited, lt_top_iff_ne_top, isBounded_iff_ediam_ne_top,
    Ne, EReal.coe_ennreal_eq_top_iff]
abbrev BoundedExactlyWhenExtendedDiameterIsBelowInfinity := @theorem_7_1_1_i

theorem theorem_7_1_1_ii (center : X) :
    IsBounded S ↔ ∃ radius > 0, S ⊆ closedBall center radius :=
  ⟨fun bound => bound.subset_closedBall_lt 0 center,
    fun ⟨_, _, inside⟩ => isBounded_closedBall.subset inside⟩
abbrev PositiveEnclosingRadiusAtAnyCenter := @theorem_7_1_1_ii

theorem theorem_7_1_1_iii [Nonempty X] :
    IsBounded S ↔ ∃ center : X, ∃ radius > 0, S ⊆ ball center radius := by
  obtain ⟨center⟩ := ‹Nonempty X›
  exact ⟨fun bound => ⟨center, bound.subset_ball_lt 0 center⟩,
    fun ⟨_, _, _, inside⟩ => isBounded_ball.subset inside⟩
abbrev ExistenceOfAnEnclosingOpenBall := @theorem_7_1_1_iii

theorem definition_7_1_2 :
    IsBounded S ↔ IsEmpty X ∨ ∃ center : X, ∃ radius > 0, S ⊆ ball center radius := by
  cases isEmpty_or_nonempty X with
  | inl empty => exact iff_of_true (by simp [Set.eq_empty_of_isEmpty S]) (.inl empty)
  | inr present =>
    letI := present
    exact (theorem_7_1_1_iii (S := S)).trans
      ⟨Or.inr, fun alternative => alternative.resolve_left (not_isEmpty_iff.mpr present)⟩
abbrev BoundedSubsetIncludingEmptyCarrier := @definition_7_1_2

abbrev definition_7_1_2_space (X : Type*) [MetricSpace X] := IsBounded (univ : Set X)
abbrev BoundedMetricSpace := @definition_7_1_2_space

theorem example_7_1_3 {A : Set ℝ} :
    IsBounded A ↔ ∃ a b : ℝ, a < b ∧ A ⊆ Icc a b := by
  constructor
  · intro bound
    obtain ⟨radius, positive, inside⟩ := bound.subset_closedBall_lt 0 0
    refine ⟨-radius, radius, by linarith, fun x member => ?_⟩
    simpa [Real.dist_eq, abs_le] using mem_closedBall.mp (inside member)
  exact fun ⟨a, b, _, inside⟩ => (isBounded_Icc a b).subset inside
abbrev BoundedRealSetsFitAFiniteInterval := @example_7_1_3

theorem example_7_1_3_intervals (a b : ℝ) :
    IsBounded (Icc a a) ∧ IsBounded (Icc a b) ∧ IsBounded (Ico a b) ∧
    IsBounded (Ioc a b) ∧ IsBounded (Ioo a b) ∧ ¬ IsBounded (Ioi a) ∧
    ¬ IsBounded (Ici a) ∧ ¬ IsBounded (Iio b) ∧ ¬ IsBounded (Iic b) ∧
    ¬ IsBounded (univ : Set ℝ) := by
  obtain ⟨right, rightClosed, left, leftClosed, whole⟩ := example_2_1_5_unbounded a b
  refine ⟨isBounded_Icc _ _, isBounded_Icc _ _, isBounded_Ico _ _, isBounded_Ioc _ _,
    isBounded_Ioo _ _, ?_⟩
  simp [theorem_7_1_1_i, right, rightClosed, left, leftClosed, whole]
abbrev FiniteEndpointsDistinguishBoundedRealIntervals := example_7_1_3_intervals

theorem example_7_1_5_ball (center : X) (radius : ℝ) :
    IsBounded (ball center radius) ∧ IsBounded (closedBall center radius) :=
  ⟨isBounded_ball, isBounded_closedBall⟩
abbrev OpenAndClosedBallsAreBounded := @example_7_1_5_ball

theorem example_7_1_5_subset (bound : IsBounded S) (inside : T ⊆ S) : IsBounded T :=
  bound.subset inside
abbrev SubsetsInheritBounds := @example_7_1_5_subset

theorem example_7_1_5_inter {family : Set (Set X)} (member : S ∈ family)
    (bound : IsBounded S) : IsBounded (⋂₀ family) := bound.subset (sInter_subset_of_mem member)
abbrev OneBoundedMemberBoundsTheIntersection := @example_7_1_5_inter

theorem example_7_1_5_finite (finite : S.Finite) : IsBounded S := finite.isBounded
abbrev FiniteSetsAreBounded := @example_7_1_5_finite

theorem exercise_7_1 {family : Set (Set X)} (finite : family.Finite)
    (bounds : ∀ A ∈ family, IsBounded A) : IsBounded (⋃₀ family) :=
  (isBounded_sUnion finite).mpr bounds
abbrev FiniteUnionsPreserveBounds := @exercise_7_1

theorem exercise_7_3 (bound : IsBounded S) : IsBounded (closure S) :=
  isBounded_closure_iff.mpr bound
abbrev ClosurePreservesBoundedness := @exercise_7_3

theorem theorem_7_6_1_i {x : ℕ → X} (cauchy : CauchySeq x) : IsBounded (range x) :=
  cauchy.isBounded_range
abbrev CauchySequencesAreBounded := @theorem_7_6_1_i

theorem theorem_7_6_1_ii {x : ℕ → X} {z : X} (limit : Tendsto x atTop (𝓝 z)) :
    IsBounded (range x) := theorem_7_6_1_i limit.cauchySeq
abbrev ConvergentSequencesAreBounded := @theorem_7_6_1_ii

def boundedFor {E : Type*} (space : MetricSpace E) (A : Set E) :=
  letI := space
  IsBounded A

theorem boundedForPairs {E : Type*} (space : MetricSpace E) (A : Set E) :
    boundedFor space A ↔ ∃ C : ℝ, ∀ x ∈ A, ∀ y ∈ A, space.dist x y ≤ C := by
  letI := space
  exact Metric.isBounded_iff

section Product
variable {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Type*} [∀ i, MetricSpace (E i)]
  {d : (∀ i, E i) → (∀ i, E i) → ℝ}

theorem theorem_7_2_1 (conserving : definition_1_6_2 d) (A : Set (∀ i, E i)) :
    boundedFor conserving.1.toSpace A ↔ ∀ i, IsBounded ((fun x => x i) '' A) := by
  rw [boundedForPairs]
  simp only [Metric.isBounded_image_iff]
  constructor
  · rintro ⟨bound, controls⟩ i
    exact ⟨bound, fun x hx y hy =>
      (dist_le_pi_dist x y i).trans ((conserving.2 x y).1.trans (controls x hx y hy))⟩
  intro bounds
  choose bound controls using bounds
  exact ⟨∑ i, bound i, fun x hx y hy =>
    (conserving.2 x y).2.trans (Finset.sum_le_sum fun i _ => controls i x hx y hy)⟩
abbrev ConservingBoundednessExactlyByProjections := @theorem_7_2_1

theorem p122_l05 (conserving : definition_1_6_2 d) (A : ∀ i, Set (E i))
    (bounds : ∀ i, IsBounded (A i)) : boundedFor conserving.1.toSpace (univ.pi A) := by
  apply (theorem_7_2_1 conserving _).mpr
  intro i
  exact (bounds i).subset (by rintro _ ⟨x, hx, rfl⟩; exact hx i trivial)
abbrev FiniteBoxesOfBoundedFactorsAreBounded := @p122_l05

theorem example_7_2_2 {metric : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (conserving : definition_1_6_2 (X := fun _ : Fin 3 => ℝ) metric)
    (A : Set (Fin 3 → ℝ)) :
    boundedFor conserving.1.toSpace A ↔ ∃ lower upper : Fin 3 → ℝ,
      (∀ i, lower i < upper i) ∧ A ⊆ univ.pi (fun i => Icc (lower i) (upper i)) := by
  rw [theorem_7_2_1 conserving]
  constructor
  · intro bounds
    choose lower upper properties using fun i => example_7_1_3.mp (bounds i)
    exact ⟨lower, upper, fun i => (properties i).1, fun x hx i _ =>
      (properties i).2 ⟨x, hx, rfl⟩⟩
  rintro ⟨lower, upper, _, inside⟩ i
  apply (isBounded_Icc (lower i) (upper i)).subset
  rintro _ ⟨x, hx, rfl⟩
  exact inside hx i trivial
abbrev ThreeDimensionalBoxCriterion := @example_7_2_2

end Product
end OSearcoid.MetricSpaces.Chapter07
