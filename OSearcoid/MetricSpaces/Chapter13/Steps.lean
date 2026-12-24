import OSearcoid.MetricSpaces.Chapter13.Spaces
import OSearcoid.MetricSpaces.Chapter08.Square
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter13

open Chapter01 Chapter04 Chapter08 Chapter09

def p259_l16 : MetricSpace NonnegativeRay :=
  (exercise_1_16 (metricDist NonnegativeRay) fun x => (⌊x.val⌋ : ℝ)).toSpace
abbrev UnitStaircaseMetric := p259_l16

def p259_l17 : MetricSpace NonnegativeRay :=
  (exercise_1_16 (metricDist NonnegativeRay) fun x => (⌊2*x.val⌋ : ℝ)/2).toSpace
abbrev HalfStepStaircaseMetric := p259_l17

private def halve : NonnegativeRay ≃ NonnegativeRay where
  toFun x := ⟨x.val/2, div_nonneg x.property (by norm_num : (0 : ℝ) ≤ 2)⟩
  invFun x := ⟨2*x.val, mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) x.property⟩
  left_inv x := Subtype.ext (by change 2 * (x.val/2) = x.val; ring)
  right_inv x := Subtype.ext (by change 2 * x.val / 2 = x.val; ring)

theorem p259_l20 (x y : NonnegativeRay) :
    p259_l17.dist x y = p259_l16.dist (halve.symm x) (halve.symm y) / 2 := by
  change dist x.val y.val + |(⌊2*x.val⌋ : ℝ)/2 - (⌊2*y.val⌋ : ℝ)/2| =
    (dist (2*x.val) (2*y.val) + |(⌊2*x.val⌋ : ℝ) - (⌊2*y.val⌋ : ℝ)|)/2
  rw [Real.dist_eq, Real.dist_eq, ← sub_div, ← mul_sub, abs_mul, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring
abbrev DoublingCoordinatesDoublesTheHalfStepDistance := p259_l20

theorem example_13_6_6_pairing :
    @PositiveLipschitzConstant _ _ p259_l16 p259_l17 (1/2) halve ∧
    @PositiveLipschitzConstant _ _ p259_l17 p259_l16 2 halve.symm := by
  refine ⟨⟨by norm_num, fun x y => ?_⟩, ⟨by norm_num, fun x y => ?_⟩⟩
  · change p259_l17.dist (halve x) (halve y) ≤ 1/2 * p259_l16.dist x y
    rw [p259_l20, halve.symm_apply_apply, halve.symm_apply_apply]
    linarith
  change p259_l16.dist (halve.symm x) (halve.symm y) ≤ 2 * p259_l17.dist x y
  rw [p259_l20]; linarith
abbrev HalvingAndDoublingGiveReciprocalLipschitzConstants := example_13_6_6_pairing

private def middleStep : Set NonnegativeRay := {x | x.val ∈ Set.Ico (1/2) 1}

private theorem stepCriterion (x : NonnegativeRay) : x ∈ middleStep ↔ ⌊2*x.val⌋ = 1 := by
  rw [Int.floor_eq_iff, Int.cast_one]
  change (1/2 ≤ x.val ∧ x.val < 1) ↔ _
  constructor <;> rintro ⟨lower, upper⟩ <;> constructor <;> linarith

theorem p259_l19_open : middleStep ∈ MetricTopology p259_l17 := by
  apply (metricOpensCriterion _ _).mpr
  intro x member
  refine ⟨1/2, by norm_num, fun y near => (stepCriterion y).mpr ?_⟩
  change dist y.val x.val + |(⌊2*y.val⌋ : ℝ)/2 - (⌊2*x.val⌋ : ℝ)/2| < 1/2 at near
  rw [(stepCriterion x).mp member, Int.cast_one] at near
  have small := abs_lt.mp (show |(⌊2*y.val⌋ : ℝ)/2 - 1/2| < 1/2 by
    linarith [dist_nonneg (x := y.val) (y := x.val)])
  have lower : (0:ℤ) < ⌊2*y.val⌋ := by
    exact_mod_cast (show (0:ℝ) < ⌊2*y.val⌋ by linarith [small.1])
  have upper : ⌊2*y.val⌋ < (2:ℤ) := by
    exact_mod_cast (show (⌊2*y.val⌋ : ℝ) < 2 by linarith [small.2])
  omega
abbrev ACompleteHalfStepIsOpenInTheFineStaircase := p259_l19_open

theorem p259_l19_failure : middleStep ∉ MetricTopology p259_l16 := by
  let x : NonnegativeRay := ⟨1/2, by norm_num⟩
  intro opened
  obtain ⟨r, positive, contained⟩ := (metricOpensCriterion _ _).mp opened x
    (by change (1:ℝ)/2 ≤ 1/2 ∧ (1:ℝ)/2 < 1; norm_num)
  let step := min (r/2) (1/4)
  have above : 0 < step := lt_min (half_pos positive) (by norm_num)
  have upper : step ≤ 1/4 := min_le_right _ _
  let y : NonnegativeRay := ⟨1/2-step, by change 0 ≤ 1/2-step; linarith⟩
  have outside : y ∉ middleStep := fun member =>
    (show 1/2-step < 1/2 by linarith).not_ge member.1
  apply outside
  apply contained y
  change dist (1/2-step) (1/2 : ℝ) + |(⌊1/2-step⌋ : ℝ) - (⌊(1/2 : ℝ)⌋ : ℝ)| < r
  rw [Real.dist_eq, Int.floor_eq_zero_iff.mpr (show 1/2-step ∈ Set.Ico 0 1
    by constructor <;> linarith), Int.floor_eq_zero_iff.mpr (by norm_num : (1/2:ℝ) ∈ Set.Ico 0 1),
    sub_self, abs_zero, add_zero, abs_lt]
  constructor <;> linarith [show step ≤ r/2 from min_le_left _ _]
abbrev TheSameHalfStepIsNotOpenInTheCoarseStaircase := p259_l19_failure

theorem example_13_6_6 :
    @LipschitzEquivalentSpaces NonnegativeRay NonnegativeRay p259_l16 p259_l17 ∧
    ¬ TopologicallyEquivalent p259_l16 p259_l17 :=
  ⟨⟨halve, ⟨_, example_13_6_6_pairing.1⟩, ⟨_, example_13_6_6_pairing.2⟩⟩,
    fun same => p259_l19_failure ((definition_13_1_2_equivalent.mp same).1 p259_l19_open)⟩
abbrev BiLipschitzSpacesCanHaveIncompatibleMetricsOnTheSameSet := example_13_6_6

end OSearcoid.MetricSpaces.Chapter13
