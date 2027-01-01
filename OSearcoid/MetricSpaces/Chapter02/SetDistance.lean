import OSearcoid.MetricSpaces.Chapter02.DistanceBounds
import Mathlib.Order.Interval.Set.ProjIcc

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter02

open Set Metric Chapter01
open scoped ENNReal

variable {X : Type*} [MetricSpace X] {A B : Set X}

def definition_2_7_1 (A B : Set X) : ℝ≥0∞ := ⨅ a ∈ A, ⨅ b ∈ B, edist a b
abbrev SetDistance {X : Type*} [MetricSpace X] := @definition_2_7_1 X _

theorem setDistance_le {a b : X} (left : a ∈ A) (right : b ∈ B) :
    SetDistance A B ≤ edist a b :=
  iInf₂_le_of_le a left (iInf₂_le b right)

theorem theorem_2_7_2 (x : X) (A B : Set X) :
    SetDistance A B ≤ PointDistance x A + PointDistance x B := by
  refine ENNReal.le_iInf₂_add_iInf₂ fun a left b right => ?_
  exact (setDistance_le left right).trans (by rw [edist_comm x a]; exact edist_triangle _ _ _)
abbrev SetDistanceViaPoint := @theorem_2_7_2

theorem example_2_7_3_finite (left : A.Nonempty) (right : B.Nonempty) :
    0 ≤ SetDistance A B ∧ SetDistance A B < ∞ := by
  obtain ⟨a, memberA⟩ := left
  obtain ⟨b, memberB⟩ := right
  exact ⟨bot_le, (setDistance_le memberA memberB).trans_lt (edist_lt_top a b)⟩
abbrev NonemptySetDistanceFinite := @example_2_7_3_finite

theorem example_2_7_3_inter (common : (A ∩ B).Nonempty) : SetDistance A B = 0 := by
  obtain ⟨x, left, right⟩ := common
  exact nonpos_iff_eq_zero.mp ((setDistance_le left right).trans_eq (edist_self x))
abbrev IntersectingSetsHaveZeroDistance := @example_2_7_3_inter

theorem example_2_7_3_disjoint :
    Disjoint (Ioo (0 : ℝ) 1) (Ioo 1 2) ∧ SetDistance (Ioo (0 : ℝ) 1) (Ioo 1 2) = 0 := by
  refine ⟨disjoint_left.mpr (fun _ left right => not_lt.mpr left.2.le right.1), ?_⟩
  have left := mem_closure_iff_infEDist_zero.mp
    ((isLUB_Ioo (zero_lt_one : (0 : ℝ) < 1)).mem_closure (nonempty_Ioo.mpr zero_lt_one))
  have right := mem_closure_iff_infEDist_zero.mp
    ((isGLB_Ioo (one_lt_two : (1 : ℝ) < 2)).mem_closure (nonempty_Ioo.mpr one_lt_two))
  apply nonpos_iff_eq_zero.mp
  simpa only [PointDistance, definition_2_2_1, left, right, add_zero] using
    theorem_2_7_2 (1 : ℝ) (Ioo 0 1) (Ioo 1 2)
abbrev AdjacentOpenIntervalsHaveZeroDistance := example_2_7_3_disjoint

theorem example_2_7_3_empty (A : Set X) : SetDistance A ∅ = ∞ := by
  simp [SetDistance, definition_2_7_1]
abbrev InfiniteDistanceToEmptySet := @example_2_7_3_empty

theorem example_2_7_4_symmetry (A B : Set X) : SetDistance A B = SetDistance B A := by
  have direction (S T : Set X) : SetDistance S T ≤ SetDistance T S :=
    le_iInf₂ fun t memberT => le_iInf₂ fun s memberS =>
      (setDistance_le memberS memberT).trans_eq (edist_comm _ _)
  exact le_antisymm (direction A B) (direction B A)
abbrev SetDistanceSymmetric := @example_2_7_4_symmetry

theorem example_2_7_4_singletons (a b : X) : SetDistance {a} {b} = edist a b := by
  simp [SetDistance, definition_2_7_1]
abbrev SetDistanceOnSingletons := @example_2_7_4_singletons

-- `[Nontrivial X]` added because of Errata OSearcoid-003.
theorem example_2_7_4_failure (X : Type*) [MetricSpace X] [Nontrivial X] :
    ∃ A B C : Set X, A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧ A ≠ B ∧
      SetDistance A B = 0 ∧ SetDistance A B + SetDistance B C < SetDistance A C := by
  obtain ⟨a, b, distinct⟩ := exists_pair_ne X
  have left := example_2_7_3_inter (A := {a}) (B := {a, b}) ⟨a, by simp⟩
  have right := example_2_7_3_inter (A := {a, b}) (B := {b}) ⟨b, by simp⟩
  refine ⟨{a}, {a, b}, {b}, ⟨a, rfl⟩, ⟨a, by simp⟩, ⟨b, rfl⟩, ?_, left, ?_⟩
  · intro equal
    exact distinct (show b = a from
      (show b ∈ ({a} : Set X) by rw [equal]; simp)).symm
  rw [left, right, add_zero, example_2_7_4_singletons]
  exact bot_lt_iff_ne_bot.mpr (mt edist_eq_zero.mp distinct)
abbrev SetDistanceViolatesTriangleAndSeparation := @example_2_7_4_failure

theorem p049_l15_counterexample :
    IsMetric (fun A B : {S : Set Unit // S.Nonempty} => (SetDistance A.val B.val).toReal) := by
  have allEqual (A : {S : Set Unit // S.Nonempty}) : A.val = univ := by
    obtain ⟨a, member⟩ := A.property
    exact eq_univ_of_forall fun b => Subsingleton.elim a b ▸ member
  letI : Subsingleton {S : Set Unit // S.Nonempty} :=
    ⟨fun A B => Subtype.ext ((allEqual A).trans (allEqual B).symm)⟩
  apply (example_1_1_4 _ _).mpr
  funext A B
  rw [allEqual A, allEqual B, example_2_7_3_inter (A := (univ : Set Unit)) (B := univ)
    ⟨(), mem_univ _, mem_univ _⟩, ENNReal.toReal_zero]
abbrev OnePointHyperspaceIsMetric := p049_l15_counterexample

abbrev p049_l19 (A B : Set X) := hausdorffEDist A B
abbrev HausdorffGap {X : Type*} [MetricSpace X] := @p049_l19 X _

theorem p049_l22 (A B : Set X) : 0 ≤ HausdorffGap A B ∧ HausdorffGap A B = HausdorffGap B A :=
  ⟨bot_le, hausdorffEDist_comm⟩
abbrev HausdorffNonnegativeSymmetric := @p049_l22

private theorem interval_upper (A B : Endpoints) {x : ℝ} (member : x ∈ Icc A.val.1 A.val.2) :
    ∃ y ∈ Icc B.val.1 B.val.2, edist x y ≤ ENNReal.ofReal (endpointGap A B) := by
  let y := projIcc B.val.1 B.val.2 B.property x
  refine ⟨y.val, y.property, ?_⟩
  rw [edist_dist, Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  unfold y endpointGap
  rcases le_total x B.val.1 with below | aboveLeft
  · rw [projIcc_of_le_left B.property below]
    change |x - B.val.1| ≤ _
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr below)]
    exact (sub_le_sub le_rfl member.1).trans ((le_abs_self _).trans (le_max_left _ _))
  rcases le_total B.val.2 x with above | belowRight
  · rw [projIcc_of_right_le B.property above]
    change |x - B.val.2| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr above), abs_sub_comm B.val.2 A.val.2]
    exact (sub_le_sub member.2 le_rfl).trans ((le_abs_self _).trans (le_max_right _ _))
  rw [projIcc_of_mem B.property (show x ∈ Icc B.val.1 B.val.2 from ⟨aboveLeft, belowRight⟩)]
  change |x - x| ≤ _
  rw [sub_self, abs_zero]
  exact (abs_nonneg _).trans (le_max_left _ _)

private theorem interval_lower (A B : Endpoints) :
    ENNReal.ofReal (B.val.1 - A.val.1) ≤ HausdorffGap (Icc A.val.1 A.val.2) (Icc B.val.1 B.val.2) ∧
    ENNReal.ofReal (A.val.2 - B.val.2) ≤ HausdorffGap (Icc A.val.1 A.val.2) (Icc B.val.1 B.val.2) := by
  constructor
  · refine le_trans ?_ (infEDist_le_hausdorffEDist_of_mem (left_mem_Icc.mpr A.property))
    refine le_infEDist.mpr fun y member => ?_
    rw [edist_dist, Real.dist_eq, abs_sub_comm]
    exact ENNReal.ofReal_le_ofReal ((sub_le_sub member.1 le_rfl).trans (le_abs_self _))
  refine le_trans ?_ (infEDist_le_hausdorffEDist_of_mem (right_mem_Icc.mpr A.property))
  refine le_infEDist.mpr fun y member => ?_
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal ((sub_le_sub le_rfl member.2).trans (le_abs_self _))

theorem p049_l23 (A B : Endpoints) :
    HausdorffGap (Icc A.val.1 A.val.2) (Icc B.val.1 B.val.2) = ENNReal.ofReal (endpointGap A B) := by
  have symmetric : endpointGap B A = endpointGap A B := by
    unfold endpointGap
    rw [abs_sub_comm A.val.1, abs_sub_comm A.val.2]
  apply le_antisymm
  · refine hausdorffEDist_le_of_mem_edist (fun _ member => interval_upper A B member) ?_
    rw [← symmetric]
    exact fun _ member => interval_upper B A member
  have forward := interval_lower A B
  have reverse := interval_lower B A
  unfold HausdorffGap p049_l19 at reverse ⊢
  rw [hausdorffEDist_comm] at reverse
  simp only [endpointGap, abs_eq_max_neg, neg_sub, ENNReal.ofReal_max, max_le_iff]
  exact ⟨⟨forward.1, reverse.1⟩, reverse.2, forward.2⟩
abbrev IntervalHausdorffEqualsEndpointGap := p049_l23

theorem p049_l24 :
    ∃ A B : Set ℝ, A.Nonempty ∧ B.Nonempty ∧ A ≠ B ∧ HausdorffGap A B = 0 := by
  refine ⟨Ioo 0 1, Icc 0 1, nonempty_Ioo.mpr zero_lt_one,
    nonempty_Icc.mpr zero_le_one, ((p026_l54.2.2 0 1 zero_lt_one).1).symm, ?_⟩
  exact hausdorffEDist_zero_iff_closure_eq_closure.mpr
    ((closure_Ioo zero_ne_one).trans isClosed_Icc.closure_eq.symm)
abbrev HausdorffFailsToSeparateNonclosedSets := p049_l24

end OSearcoid.MetricSpaces.Chapter02
