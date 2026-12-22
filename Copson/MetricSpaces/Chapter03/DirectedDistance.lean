import Copson.MetricSpaces.Chapter02.Subsets

noncomputable section
open Metric Set
namespace Copson.MetricSpaces.Chapter03
open Chapter02

variable {X : Type*} [MetricSpace X] {A B C : Set X}

def exercise_3_19_rho (A B : Set X) := sSup ((fun x => infDist x A) '' B)
abbrev DirectedDistance (A B : Set X) := exercise_3_19_rho A B
abbrev ClosedMembers (X : Type*) [MetricSpace X] := {A : Set X // IsClosed A ∧ A.Nonempty}

variable (bounded : IsBoundedMetric (dist : X → X → ℝ))
include bounded

private lemma directedSupremum (inhabitedA : A.Nonempty) (inhabitedB : B.Nonempty) :
    IsLUB ((fun x => infDist x A) '' B) (DirectedDistance A B) := by
  refine isLUB_csSup (inhabitedB.image _) ?_
  obtain ⟨bound, _, upper⟩ := bounded
  obtain ⟨a, member⟩ := inhabitedA
  refine ⟨bound, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  exact (infDist_le_dist_of_mem member).trans (upper x a)

private lemma directedUpper (inhabitedA : A.Nonempty) {b : X} (member : b ∈ B) :
    infDist b A ≤ DirectedDistance A B :=
  (directedSupremum bounded inhabitedA (B := B) ⟨b, member⟩).1 ⟨b, member, rfl⟩

theorem exercise_3_19_i (inhabitedA : A.Nonempty) (inhabitedB : B.Nonempty)
    (x : X) {ε : ℝ} (positive : 0 < ε) :
    ∃ b ∈ B, ∃ a ∈ A, dist b x ≤ infDist x B + ε ∧ dist a b ≤ infDist b A + ε := by
  obtain ⟨b, inB, first⟩ := (infDist_lt_iff inhabitedB).mp (lt_add_of_pos_right (infDist x B) positive)
  obtain ⟨a, inA, second⟩ := (infDist_lt_iff inhabitedA).mp (lt_add_of_pos_right (infDist b A) positive)
  exact ⟨b, inB, a, inA, (dist_comm b x).trans_le first.le, (dist_comm a b).trans_le second.le⟩
abbrev TwoSuccessiveApproximations := @exercise_3_19_i

theorem exercise_3_19_ii (inhabitedA : A.Nonempty) (inhabitedB : B.Nonempty)
    (x : X) {ε : ℝ} (positive : 0 < ε) :
    infDist x A ≤ DirectedDistance A B + infDist x B + 2 * ε := by
  obtain ⟨b, inB, a, inA, first, second⟩ :=
    exercise_3_19_i bounded inhabitedA inhabitedB x positive
  calc
    infDist x A ≤ dist x a := infDist_le_dist_of_mem inA
    _ = dist a x := dist_comm x a
    _ ≤ dist a b + dist b x := dist_triangle _ _ _
    _ ≤ _ := by linarith [directedUpper bounded inhabitedA inB]
abbrev DirectedDistancePointBound := @exercise_3_19_ii

theorem exercise_3_19_iii (inhabitedA : A.Nonempty) (inhabitedB : B.Nonempty)
    (inhabitedC : C.Nonempty) :
    DirectedDistance A C ≤ DirectedDistance A B + DirectedDistance B C := by
  apply (directedSupremum bounded inhabitedA inhabitedC).2
  rintro _ ⟨x, inC, rfl⟩
  change infDist x A ≤ DirectedDistance A B + DirectedDistance B C
  by_contra! exceeds
  have positive := div_pos (sub_pos.mpr exceeds) (show (0 : ℝ) < 4 by norm_num)
  linarith [exercise_3_19_ii bounded inhabitedA inhabitedB x positive,
    directedUpper bounded inhabitedB inC]
abbrev DirectedDistanceTriangle := @exercise_3_19_iii

private lemma containmentTest (closed : IsClosed A)
    (inhabitedA : A.Nonempty) (inhabitedB : B.Nonempty) :
    DirectedDistance A B ≤ 0 ↔ B ⊆ A := by
  constructor
  · intro bound b member
    exact (closed.mem_iff_infDist_zero inhabitedA).mpr
      (((directedUpper bounded inhabitedA member).trans bound).antisymm infDist_nonneg)
  · intro contained
    apply (directedSupremum bounded inhabitedA inhabitedB).2
    rintro _ ⟨b, member, rfl⟩
    exact (infDist_zero_of_mem (contained member)).le

private lemma directedNonnegative (inhabitedA : A.Nonempty) (inhabitedB : B.Nonempty) :
    0 ≤ DirectedDistance A B := by
  obtain ⟨b, member⟩ := inhabitedB
  exact infDist_nonneg.trans (directedUpper bounded inhabitedA member)

theorem exercise_3_19_iv :
    IsMetric (fun A B : ClosedMembers X =>
      max (DirectedDistance A.val B.val) (DirectedDistance B.val A.val)) := by
  constructor
  · intro A B
    constructor
    · intro zero
      have bounds := max_le_iff.mp zero.le
      exact Subtype.ext (Subset.antisymm
        ((containmentTest bounded B.property.1 B.property.2 A.property.2).mp bounds.2)
        ((containmentTest bounded A.property.1 A.property.2 B.property.2).mp bounds.1))
    · intro same
      subst B
      simp only [max_self]
      exact le_antisymm
        ((containmentTest bounded A.property.1 A.property.2 A.property.2).mpr Subset.rfl)
        (directedNonnegative bounded A.property.2 A.property.2)
  · intro A B C
    apply max_le
    · exact (exercise_3_19_iii bounded B.property.2 A.property.2 C.property.2).trans
        (add_le_add (le_max_right _ _) (le_max_left _ _))
    · rw [add_comm]
      exact (exercise_3_19_iii bounded C.property.2 A.property.2 B.property.2).trans
        (add_le_add (le_max_right _ _) (le_max_left _ _))
abbrev ClosedSetHausdorffMetric := @exercise_3_19_iv

end Copson.MetricSpaces.Chapter03
