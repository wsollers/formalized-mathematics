import OSearcoid.MetricSpaces.Chapter07.Bounds
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter07

open Set Metric Bornology Filter Chapter01 Chapter02 Chapter06
open scoped Topology
variable {X : Type*} [MetricSpace X]

def definition_7_3_1 (X : Type*) [MetricSpace X] :=
  {S : Set X // S.Nonempty ∧ IsClosed S ∧ IsBounded S}
abbrev ClosedBoundedSets := @definition_7_3_1

def gap (A B : definition_7_3_1 X) := hausdorffDist A.val B.val

theorem finiteGap (A B : definition_7_3_1 X) : hausdorffEDist A.val B.val ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded A.property.1 B.property.1
    A.property.2.2 B.property.2.2

theorem theorem_7_3_1 : IsMetric (gap (X := X)) := by
  refine ⟨fun _ _ => hausdorffDist_nonneg, fun A B => ?_, fun _ _ => hausdorffDist_comm,
    fun A B _ => hausdorffDist_triangle (finiteGap A B)⟩
  exact (A.property.2.1.hausdorffDist_zero_iff_eq B.property.2.1 (finiteGap A B)).trans
    ⟨Subtype.ext, fun equality => congrArg Subtype.val equality⟩
abbrev HausdorffMetricOnClosedBoundedSets := @theorem_7_3_1

instance : MetricSpace (definition_7_3_1 X) := theorem_7_3_1.toSpace

def directedGap (A B : definition_7_3_1 X) := ⨆ x : A.val, infDist x.val B.val

theorem gapBounds (A B : definition_7_3_1 X) :
    (∀ x ∈ A.val, infDist x B.val ≤ directedGap A B) ∧ directedGap A B ≤ gap A B := by
  letI : Nonempty A.val := A.property.1.to_subtype
  have upper (x : A.val) : infDist x.val B.val ≤ gap A B :=
    infDist_le_hausdorffDist_of_mem x.property (finiteGap A B)
  have bounded : BddAbove (range fun x : A.val => infDist x.val B.val) :=
    ⟨gap A B, by rintro _ ⟨x, rfl⟩; exact upper x⟩
  exact ⟨fun x hx => le_ciSup bounded ⟨x, hx⟩, ciSup_le upper⟩

theorem p123_l09 (A B : definition_7_3_1 X) :
    dist A B = max (directedGap B A) (directedGap A B) := by
  obtain ⟨a, member⟩ := A.property.1
  apply le_antisymm
  · apply hausdorffDist_le_of_infDist
    · exact infDist_nonneg.trans (((gapBounds A B).1 a member).trans (le_max_right _ _))
    · exact fun x hx => ((gapBounds A B).1 x hx).trans (le_max_right _ _)
    exact fun y hy => ((gapBounds B A).1 y hy).trans (le_max_left _ _)
  exact max_le ((gapBounds B A).2.trans_eq (dist_comm B A)) (gapBounds A B).2
abbrev HausdorffDistanceAsMaximumOfTwoSuprema := @p123_l09

def singletonSet (x : X) : definition_7_3_1 X :=
  ⟨{x}, singleton_nonempty x, isClosed_singleton, isBounded_singleton⟩

theorem p122_l37 : Isometry (singletonSet (X := X)) :=
  Isometry.of_dist_eq fun _ _ => hausdorffDist_singleton
abbrev SingletonsRecoverOriginalDistances := @p122_l37

def disk (radius : ℝ) := closedBall (0 : ℂ) radius

theorem example_7_3_2_disks :
    (disk 1 ⊆ disk 2) ∧ (∀ r ∈ Icc (1 : ℝ) 2, (disk r).Nonempty ∧
      IsClosed (disk r) ∧ IsBounded (disk r)) :=
  ⟨closedBall_subset_closedBall (by norm_num), fun _ hr =>
    ⟨⟨0, mem_closedBall_self (zero_le_one.trans hr.1)⟩, isClosed_closedBall, isBounded_closedBall⟩⟩
abbrev NestedComplexDisksBelongToHyperspace := example_7_3_2_disks

theorem example_7_3_2_distance (z : ℂ) :
    infDist z (disk 1) = max 0 (‖z‖ - 1) := by
  by_cases inside : ‖z‖ ≤ 1
  · rw [infDist_zero_of_mem (show z ∈ disk 1 by simpa [disk] using inside),
      max_eq_left (sub_nonpos.mpr inside)]
  have large := lt_of_not_ge inside
  have positive : 0 < ‖z‖ := zero_lt_one.trans large
  rw [max_eq_right (sub_nonneg.mpr large.le)]
  refine le_antisymm ?_ ((le_infDist ⟨0, mem_closedBall_self zero_le_one⟩).mpr ?_)
  · let w := ‖z‖⁻¹ • z
    have unit : ‖w‖ = 1 := by
      simp [w, norm_smul, abs_of_pos positive, positive.ne']
    apply (infDist_le_dist_of_mem (show w ∈ disk 1 by simp [disk, unit])).trans
    rw [dist_eq_norm, show z - w = (1 - ‖z‖⁻¹) • z by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
        (inv_le_one_of_one_le₀ large.le)), sub_mul, one_mul, inv_mul_cancel₀ positive.ne']
  intro y member
  have small : ‖y‖ ≤ 1 := by simpa [disk] using member
  rw [dist_eq_norm]
  exact (sub_le_sub_left small _).trans (norm_sub_norm_le _ _)
abbrev DistanceToUnitDiskIsRadialExcess := example_7_3_2_distance

theorem example_7_3_2 : hausdorffDist (disk 2) (disk 1) = 1 := by
  obtain ⟨nested, disks⟩ := example_7_3_2_disks
  obtain ⟨inner, _, boundInner⟩ := disks 1 (by norm_num)
  obtain ⟨outer, _, boundOuter⟩ := disks 2 (by norm_num)
  refine le_antisymm (hausdorffDist_le_of_infDist zero_le_one ?_ ?_) ?_
  · intro z member
    have small : ‖z‖ ≤ 2 := by simpa [disk] using member
    rw [example_7_3_2_distance]
    exact max_le zero_le_one (by linarith)
  · exact fun _ member => (infDist_zero_of_mem (nested member)).trans_le zero_le_one
  have lower := infDist_le_hausdorffDist_of_mem (show (2 : ℂ) ∈ disk 2 by norm_num [disk])
    (hausdorffEDist_ne_top_of_nonempty_of_bounded outer inner boundOuter boundInner)
  norm_num [example_7_3_2_distance] at lower
  exact lower
abbrev HausdorffGapOfRadiusTwoAndUnitDisks := example_7_3_2

local instance : Nonempty Segment := nonempty_Icc_subtype zero_le_one

def wholeSegment : definition_7_3_1 Segment :=
  ⟨univ, univ_nonempty, isClosed_univ, isCompact_univ.isBounded⟩

theorem exercise_7_8 :
    ∃ nets : ℕ → definition_7_3_1 Segment, (∀ n, (nets n).val.Finite) ∧
      Tendsto nets atTop (𝓝 wholeSegment) := by
  have covers (n : ℕ) : ∃ A : definition_7_3_1 Segment,
      A.val.Finite ∧ dist A wholeSegment ≤ reciprocal n := by
    obtain ⟨centers, finite, cover⟩ := Metric.totallyBounded_iff.mp
      (isCompact_univ (X := Segment)).totallyBounded _ (reciprocalBounds n).1
    have near (x : Segment) : ∃ y ∈ centers, dist x y ≤ reciprocal n := by
      obtain ⟨y, member, close⟩ := mem_iUnion₂.mp (cover (mem_univ x))
      exact ⟨y, member, (mem_ball.mp close).le⟩
    obtain ⟨y, member, _⟩ := near ⟨0, le_rfl, zero_le_one⟩
    refine ⟨⟨centers, ⟨y, member⟩, finite.isClosed, finite.isBounded⟩, finite, ?_⟩
    exact hausdorffDist_le_of_mem_dist (reciprocalBounds n).1.le
      (fun x _ => ⟨x, trivial, (dist_self x).trans_le (reciprocalBounds n).1.le⟩)
      (fun x _ => near x)
  choose nets properties using covers
  exact ⟨nets, fun n => (properties n).1, tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (properties n).2) example_6_1_7)⟩
abbrev FiniteNetsConvergeToTheWholeUnitInterval := exercise_7_8

open Cardinal in
theorem p140_l44 : #Segment = 𝔠 := mk_Icc_real zero_lt_one
abbrev SegmentLimitHasContinuumCardinality := p140_l44

end OSearcoid.MetricSpaces.Chapter07
