import Copson.MetricSpaces.Chapter02.Subsets
import Mathlib.Topology.UniformSpace.Separation
import Mathlib.Topology.Separation.SeparatedNhds
import Mathlib.Topology.Order.DenselyOrdered

noncomputable section
open Set
namespace Copson.MetricSpaces.Chapter05
open Chapter02

variable {X : Type*} [MetricSpace X] {A B : Set X}

def p068_l04 (A B : Set X) : Prop :=
  Disjoint A (closure B) ∧ Disjoint (closure A) B
abbrev Separated (A B : Set X) := p068_l04 A B

lemma separated_iff_neighborhoods : Separated A B ↔ SeparatedNhds A B :=
  ⟨fun apart => separatedNhds_iff_disjoint.mpr (completely_normal apart.2 apart.1),
   fun neighborhoods => ⟨neighborhoods.disjoint_closure_right, neighborhoods.disjoint_closure_left⟩⟩

lemma separated_symm (apart : Separated A B) : Separated B A :=
  ⟨apart.2.symm, apart.1.symm⟩

theorem p068_l06 (apart : Separated A B) : Disjoint A B :=
  apart.1.mono_right subset_closure
abbrev SeparatedImpliesDisjoint := @p068_l06

theorem p068_l13 {a b : X} (left : a ∈ A) (right : b ∈ B) :
    SetDistance A B ≤ dist a b :=
  csInf_le ⟨0, p027_l26 A B⟩ ⟨a, left, b, right, rfl⟩
abbrev LowerBoundOnCrossDistances := @p068_l13

theorem p068_l14 (positive : 0 < SetDistance A B) {a : X} (left : a ∈ A) :
    Disjoint (Metric.ball a (SetDistance A B / 2)) B := by
  refine disjoint_left.mpr fun b near right => ?_
  have bound := p068_l13 left right
  rw [dist_comm] at bound
  linarith [Metric.mem_ball.mp near]
abbrev HalfGapBallAvoidsOtherSet := @p068_l14

private lemma avoidsClosure (positive : 0 < SetDistance A B) : Disjoint A (closure B) := by
  refine disjoint_left.mpr fun a left adherent => ?_
  obtain ⟨b, near, right⟩ := mem_closure_iff.mp adherent (Metric.ball a (SetDistance A B / 2)) Metric.isOpen_ball
    (Metric.mem_ball_self (half_pos positive))
  exact disjoint_left.mp (p068_l14 positive left) near right

theorem p068_l09 (positive : 0 < SetDistance A B) : Separated A B :=
  ⟨avoidsClosure positive, (avoidsClosure (by rwa [p028_l02 B A] : 0 < SetDistance B A)).symm⟩
abbrev PositiveGapSeparates := @p068_l09

theorem p068_l18 : Separated (Iio (0 : ℝ)) (Ioi 0) ∧ SetDistance (Iio (0 : ℝ)) (Ioi 0) = 0 :=
  ⟨separated_iff_neighborhoods.mpr
    ⟨_, _, isOpen_Iio, isOpen_Ioi, subset_rfl, subset_rfl, p028_l04.1.symm⟩,
    (p028_l02 _ _).trans p028_l04.2⟩
abbrev SeparatedRaysWithZeroGap := p068_l18

theorem p068_l20 : Disjoint (Iio (0 : ℝ)) (Ici 0) ∧ ¬ Separated (Iio (0 : ℝ)) (Ici 0) := by
  refine ⟨disjoint_left.mpr fun _ negative nonnegative =>
      not_lt.mpr (mem_Ici.mp nonnegative) (mem_Iio.mp negative),
    fun apart => disjoint_left.mp apart.2 ?_ (show (0 : ℝ) ∈ Ici 0 from self_mem_Ici)⟩
  rw [closure_Iio]
  exact self_mem_Iic
abbrev DisjointRaysNotSeparated := p068_l20

theorem p068_l23 {C D : Set X} (left : C ⊆ A) (right : D ⊆ B)
    (apart : Separated A B) : Separated C D :=
  ⟨apart.1.mono left (closure_mono right), apart.2.mono (closure_mono left) right⟩
abbrev SeparationInheritedBySubsets := @p068_l23

theorem p068_l27 (first : IsClosed A) (second : IsClosed B) :
    Separated A B ↔ Disjoint A B := by
  simp only [Separated, p068_l04, first.closure_eq, second.closure_eq, and_self]
abbrev ClosedSetsSeparationTest := @p068_l27

theorem p068_l30 (first : IsOpen A) (second : IsOpen B) :
    Separated A B ↔ Disjoint A B :=
  ⟨p068_l06, fun disjoint =>
    separated_iff_neighborhoods.mpr ⟨_, _, first, second, subset_rfl, subset_rfl, disjoint⟩⟩
abbrev OpenSetsSeparationTest := @p068_l30

end Copson.MetricSpaces.Chapter05
