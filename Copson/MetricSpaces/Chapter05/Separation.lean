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

theorem p068_l31 (opened : IsOpen A) (disjoint : Disjoint A B) :
    Disjoint A (closure B) := by
  refine disjoint_left.mpr fun x inside adherent => ?_
  obtain ⟨r, positive, contained⟩ := Metric.isOpen_iff.mp opened x inside
  obtain ⟨y, near, member⟩ := mem_closure_iff.mp adherent (Metric.ball x r)
    Metric.isOpen_ball (Metric.mem_ball_self positive)
  exact disjoint_left.mp disjoint (contained near) member
abbrev OpenSetAvoidsDisjointClosure := @p068_l31

theorem p068_l30 (first : IsOpen A) (second : IsOpen B) :
    Separated A B ↔ Disjoint A B :=
  ⟨p068_l06, fun disjoint =>
    ⟨p068_l31 first disjoint, (p068_l31 second disjoint.symm).symm⟩⟩
abbrev OpenSetsSeparationTest := @p068_l30

private lemma openSeparatedPart (opened : IsOpen (A ∪ B)) (apart : Disjoint A (closure B)) :
    IsOpen A := by
  refine Metric.isOpen_iff.mpr fun x member => ?_
  have outside : x ∈ (closure B)ᶜ := disjoint_left.mp apart member
  obtain ⟨r, positive, contained⟩ := Metric.isOpen_iff.mp
    (opened.inter isClosed_closure.isOpen_compl) x ⟨Or.inl member, outside⟩
  refine ⟨r, positive, fun y near => ?_⟩
  obtain ⟨inside, avoids⟩ := contained near
  exact inside.resolve_right fun inB => avoids (subset_closure inB)

theorem s063_l09 (opened : IsOpen (A ∪ B)) (apart : Separated A B) :
    IsOpen A ∧ IsOpen B :=
  ⟨openSeparatedPart opened apart.1,
   openSeparatedPart (by rwa [union_comm B A]) apart.2.symm⟩
abbrev OpenPartsOfSeparatedUnion := @s063_l09

theorem s063_l19 (closed : IsClosed (A ∪ B)) (apart : Separated A B) :
    IsClosed A ∧ IsClosed B := by
  have covered : closure A ∪ closure B ⊆ A ∪ B := by
    rw [← closure_union]
    exact closed.closure_subset
  exact ⟨isClosed_of_closure_subset fun x hx =>
      (covered (Or.inl hx)).resolve_right (disjoint_left.mp apart.2 hx),
    isClosed_of_closure_subset fun x hx =>
      (covered (Or.inr hx)).resolve_left (disjoint_left.mp apart.1.symm hx)⟩
abbrev ClosedPartsOfSeparatedUnion := @s063_l19

lemma separated_union_right {C : Set X} (left : Separated A B) (right : Separated A C) :
    Separated A (B ∪ C) :=
  separated_iff_neighborhoods.mpr ((separated_iff_neighborhoods.mp left).union_right
    (separated_iff_neighborhoods.mp right))

end Copson.MetricSpaces.Chapter05
