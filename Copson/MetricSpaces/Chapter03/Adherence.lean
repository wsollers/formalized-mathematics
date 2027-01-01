import Copson.MetricSpaces.Chapter03.OpenSets
import Copson.MetricSpaces.Chapter02.Subsets
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.DiscreteSubset

noncomputable section
open Metric Set Filter Topology
namespace Copson.MetricSpaces.Chapter03

variable {X : Type*} [MetricSpace X] {A : Set X} {x : X}

theorem p038_l13 (x : X) (A : Set X) :
    x ∈ closure A ↔ ∀ radius > 0, (ball x radius ∩ A).Nonempty := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro adherent radius positive
    obtain ⟨point, member, near⟩ := adherent radius positive
    exact ⟨point, mem_ball.mpr ((dist_comm _ _).trans_lt near), member⟩
  · intro intersects radius positive
    obtain ⟨point, near, member⟩ := intersects radius positive
    exact ⟨point, member, (dist_comm _ _).trans_lt (mem_ball.mp near)⟩
abbrev AdherentPointBallTest := @p038_l13

def p038_l16 (x : X) (A : Set X) : Prop :=
  x ∈ closure A ∧ ∃ radius > 0, ball x radius ∩ A ⊆ {x}
abbrev IsolatedPoint (x : X) (A : Set X) := p038_l16 x A

lemma isolatedMember (isolated : IsolatedPoint x A) : x ∈ A := by
  obtain ⟨adherent, radius, positive, unique⟩ := isolated
  obtain ⟨point, inside⟩ := (p038_l13 x A).mp adherent radius positive
  exact (mem_singleton_iff.mp (unique inside)) ▸ inside.2

theorem p038_l18 (A : Set X) : IsDiscrete A ↔ ∀ x ∈ A, IsolatedPoint x A := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  constructor
  · intro discrete x member
    obtain ⟨U, opened, unique⟩ := discrete x member
    have inside : x ∈ U ∩ A := unique.symm ▸ mem_singleton x
    obtain ⟨radius, positive, contained⟩ := Metric.isOpen_iff.mp opened x inside.1
    exact ⟨subset_closure member, radius, positive,
      fun _ both => unique.subset ⟨contained both.1, both.2⟩⟩
  · intro isolated x member
    obtain ⟨_, radius, positive, unique⟩ := isolated x member
    exact ⟨ball x radius, isOpen_ball,
      unique.antisymm (singleton_subset_iff.mpr ⟨mem_ball_self positive, member⟩)⟩
abbrev IsolatedSetCriterion := @p038_l18

theorem p038_l21 (x : X) (A : Set X) :
    AccPt x (𝓟 A) ↔ ∀ radius > 0, ∃ y ∈ ball x radius ∩ A, y ≠ x := by
  rw [accPt_iff_nhds]
  constructor
  · exact fun allBalls radius positive => allBalls _ (ball_mem_nhds x positive)
  · intro balls U neighborhood
    obtain ⟨radius, positive, inside⟩ := Metric.mem_nhds_iff.mp neighborhood
    obtain ⟨y, ⟨near, member⟩, different⟩ := balls radius positive
    exact ⟨y, ⟨inside near, member⟩, different⟩
abbrev PuncturedBallTest := @p038_l21

theorem p038_l20 (x : X) (A : Set X) :
    AccPt x (𝓟 A) ↔ x ∈ closure A ∧ ¬ IsolatedPoint x A := by
  constructor
  · intro accumulated
    refine ⟨derivedSet_subset_closure A accumulated, ?_⟩
    rintro ⟨_, radius, positive, unique⟩
    obtain ⟨y, inside, different⟩ := (p038_l21 x A).mp accumulated radius positive
    exact different (unique inside)
  · rintro ⟨adherent, notIsolated⟩
    apply (p038_l21 x A).mpr
    intro radius positive
    by_contra! allEqual
    exact notIsolated ⟨adherent, radius, positive, fun y member => allEqual y member⟩
abbrev AccumulationIsNonisolatedAdherence := @p038_l20

theorem p038_l15 (adherent : x ∈ closure A) :
    IsolatedPoint x A ∨ AccPt x (𝓟 A) :=
  or_iff_not_imp_left.mpr fun notIsolated => (p038_l20 x A).mpr ⟨adherent, notIsolated⟩
abbrev AdherentPointAlternatives := @p038_l15

theorem p038_l23 (accumulated : AccPt x (𝓟 A)) {radius : ℝ} (positive : 0 < radius) :
    (ball x radius ∩ A).Infinite :=
  Set.Infinite.of_accPt (accumulated.nhds_inter (ball_mem_nhds x positive))
abbrev InfinitelyManyInEveryBall := @p038_l23

theorem p038_l24 (accumulated : AccPt x (𝓟 A)) {y : X} (different : y ≠ x) :
    ∃ z ∈ A, z ≠ x ∧ z ≠ y ∧ dist z x < dist y x := by
  obtain ⟨z, ⟨near, member⟩, distinct⟩ :=
    (p038_l21 x A).mp accumulated _ (dist_pos.mpr different)
  exact ⟨z, member, distinct, fun same => (mem_ball.mp near).ne (by rw [same]), near⟩
abbrev CloserDistinctWitness := @p038_l24

theorem p038_l27 : (0 : ℝ) ∉ Ioi 0 ∧ AccPt (0 : ℝ) (𝓟 (Ioi 0)) := by
  have outside : (0 : ℝ) ∉ Ioi 0 := by simp
  refine ⟨outside, (p038_l20 _ _).mpr ⟨?_, fun isolated => outside (isolatedMember isolated)⟩⟩
  rw [closure_Ioi]
  exact self_mem_Ici
abbrev AccumulationOutsideTheSet := p038_l27

theorem p038_l29_counterexample :
    infDist (0 : ℝ) ∅ = 0 ∧ (0 : ℝ) ∉ closure (∅ : Set ℝ) :=
  ⟨infDist_empty, by simp⟩
abbrev EmptySetDistanceObstruction := p038_l29_counterexample

-- `nonempty` added because of Errata Copson-010.
theorem p038_l29_corrected (nonempty : A.Nonempty) (x : X) :
    x ∈ closure A ↔ Chapter02.PointDistance x A = 0 :=
  mem_closure_iff_infDist_zero nonempty
abbrev AdherenceByZeroDistance := @p038_l29_corrected

end Copson.MetricSpaces.Chapter03
