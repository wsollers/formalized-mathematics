import Copson.MetricSpaces.Chapter03.Balls
import Mathlib.Topology.Order.DenselyOrdered

noncomputable section
open Metric Set
namespace Copson.MetricSpaces.Chapter03

variable {X ι : Type*} [MetricSpace X] {A B : Set X}

theorem p036_l15 (x : X) (A : Set X) :
    x ∈ interior A ↔ ∃ radius > 0, ball x radius ⊆ A :=
  mem_interior_iff_mem_nhds.trans Metric.mem_nhds_iff
abbrev InteriorPointBallTest := @p036_l15

abbrev p036_l17 (A : Set X) := interior A
abbrev InteriorSet := @p036_l17

theorem p036_l18 (A : Set X) : IsOpen A ↔ A ⊆ interior A :=
  subset_interior_iff_isOpen.symm
abbrev OpenByInteriorPoints := @p036_l18

theorem p036_l19 (a b : ℝ) : IsOpen (Ioo a b) := isOpen_Ioo
abbrev OpenRealInterval := p036_l19

theorem p036_l21 (a : ℝ) : IsOpen (Ioi a) := isOpen_Ioi
abbrev OpenRightRay := p036_l21

theorem p036_l24 (center : X) (radius : ℝ) (_positive : 0 < radius) :
    IsOpen (ball center radius) := isOpen_ball
abbrev BallIsOpen := @p036_l24

theorem p036_l25 {center point : X} {radius : ℝ} (inside : point ∈ ball center radius) :
    0 < radius - dist center point ∧ ball point (radius - dist center point) ⊆ ball center radius := by
  rw [mem_ball, dist_comm] at inside
  exact ⟨sub_pos.mpr inside, ball_subset_ball' (by rw [dist_comm point center]; linarith)⟩
abbrev RecenterWithRemainingRadius := @p036_l25

theorem p036_l31 (X : Type*) [MetricSpace X] : IsOpen (∅ : Set X) := isOpen_empty
abbrev EmptySetOpen := p036_l31

theorem p036_l34 (X : Type*) [MetricSpace X] : IsOpen (univ : Set X) := isOpen_univ
abbrev WholeSpaceOpen := p036_l34

def containedBalls (A : Set X) : Set (Set X) :=
  {U | U ⊆ A ∧ ∃ center radius, 0 < radius ∧ U = ball center radius}

theorem p037_l02 (A : Set X) :
    IsOpen A ↔ ∃ family : Set (Set X),
      (∀ U ∈ family, ∃ center radius, 0 < radius ∧ U = ball center radius) ∧
      A = ⋃₀ family := by
  constructor
  · intro openA
    refine ⟨containedBalls A, fun _ member => member.2, Subset.antisymm ?_ ?_⟩
    · intro x member
      obtain ⟨radius, positive, inside⟩ := Metric.isOpen_iff.mp openA x member
      exact ⟨ball x radius, ⟨inside, x, radius, positive, rfl⟩, mem_ball_self positive⟩
    · rintro x ⟨U, member, inside⟩
      exact member.1 inside
  · rintro ⟨family, balls, rfl⟩
    apply isOpen_sUnion
    intro U member
    obtain ⟨center, radius, _, rfl⟩ := balls U member
    exact isOpen_ball
abbrev OpenIffUnionOfBalls := @p037_l02

theorem p037_l04 (X : Type*) [MetricSpace X] :
    ⋃₀ (∅ : Set (Set X)) = (∅ : Set X) := sUnion_empty
abbrev EmptyBallFamily := p037_l04

theorem p037_l15 (family : ι → Set X) (opened : ∀ i, IsOpen (family i)) :
    IsOpen (⋃ i, family i) := isOpen_iUnion opened
abbrev ArbitraryOpenUnion := @p037_l15

theorem p037_l19 [Finite ι] (family : ι → Set X) (opened : ∀ i, IsOpen (family i)) :
    IsOpen (⋂ i, family i) := isOpen_iInter_of_finite opened
abbrev FiniteOpenIntersection := @p037_l19

def shrinkingInterval (n : ℕ) := Ioo (0 : ℝ) (1 + 1 / (n + 1 : ℝ))

theorem p037_l21 : (∀ n, IsOpen (shrinkingInterval n)) ∧
    (⋂ n, shrinkingInterval n) = Ioc 0 1 ∧ ¬ IsOpen (Ioc (0 : ℝ) 1) := by
  refine ⟨fun _ => isOpen_Ioo, ?_, ?_⟩
  · ext x
    rw [mem_iInter, mem_Ioc]
    constructor
    · intro member
      refine ⟨(member 0).1, le_of_not_gt fun above => ?_⟩
      obtain ⟨n, small⟩ := exists_nat_one_div_lt (sub_pos.mpr above)
      exact (member n).2.not_ge (by linarith)
    · rintro ⟨positive, bound⟩ n
      exact ⟨positive, bound.trans_lt (lt_add_of_pos_right _ (by positivity))⟩
  · intro opened
    have endpoint := subset_interior_iff_isOpen.mpr opened (right_mem_Ioc.mpr zero_lt_one)
    rw [interior_Ioc] at endpoint
    exact (lt_irrefl _) endpoint.2
abbrev InfiniteOpenIntersectionFailure := p037_l21

theorem p037_l30 {x : X} {first second : ℝ} (left : ball x first ⊆ A)
    (right : ball x second ⊆ B) (firstPos : 0 < first) (secondPos : 0 < second) :
    0 < min first second ∧ ball x (min first second) ⊆ A ∩ B :=
  ⟨lt_min firstPos secondPos, subset_inter ((ball_subset_ball (min_le_left _ _)).trans left)
    ((ball_subset_ball (min_le_right _ _)).trans right)⟩
abbrev CommonInteriorRadius := @p037_l30

theorem p037_l38 (A : Set X) : IsGreatest {U | IsOpen U ∧ U ⊆ A} (interior A) :=
  ⟨⟨isOpen_interior, interior_subset⟩, fun _ member => interior_maximal member.2 member.1⟩
abbrev LargestOpenSubset := @p037_l38

theorem p038_l02 (empty : interior A = ∅) (opened : IsOpen B) (inside : B ⊆ A) : B = ∅ :=
  subset_empty_iff.mp ((interior_maximal inside opened).trans empty.subset)
abbrev EmptyInteriorExcludesOpenParts := @p038_l02

theorem p038_l04 (A : Set X) : interior A = ⋃₀ containedBalls A := by
  apply Subset.antisymm
  · intro x member
    obtain ⟨radius, positive, inside⟩ := (p036_l15 x A).mp member
    exact ⟨ball x radius, ⟨inside, x, radius, positive, rfl⟩, mem_ball_self positive⟩
  · rintro x ⟨U, ⟨inside, _, _, _, rfl⟩, member⟩
    exact interior_maximal inside isOpen_ball member
abbrev InteriorByAllContainedBalls := @p038_l04

end Copson.MetricSpaces.Chapter03
