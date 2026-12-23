import OSearcoid.MetricSpaces.Chapter07.Uniform
import OSearcoid.MetricSpaces.Chapter06.Truncation
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter07

open Set Metric Filter Bornology MeasureTheory Chapter01 Chapter02 Chapter06
open scoped Topology Interval
local instance : Nonempty Segment := nonempty_Icc_subtype zero_le_one

def asBounded (f : C(Segment, ℝ)) : BMap Segment ℝ :=
  ⟨f, (isCompact_range f.continuous).isBounded⟩

theorem p129_l03 (f : C(Segment, ℝ)) : BoundedFunction f ∧
    IntervalIntegrable (fun t => f (clamp t)) volume (0 : ℝ) 1 :=
  ⟨(asBounded f).property, (f.continuous.comp clampContinuous).intervalIntegrable _ _⟩
abbrev ContinuousIntervalMapsAreBoundedAndIntegrable := p129_l03

theorem p129_l12 : Isometry asBounded := by
  apply isometry_iff_dist_eq.mpr
  intro f g
  change (⨆ x, dist (f x) (g x)) = dist f g
  exact ContinuousMap.dist_eq_iSup.symm
abbrev ContinuousMapsIncludeIsometricallyInBoundedFunctions := p129_l12

theorem p129_l10 {F : ℕ → C(Segment, ℝ)} {g : C(Segment, ℝ)}
    (limit : Tendsto F atTop (𝓝 g)) : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x)) :=
  theorem_7_7_1 ((p129_l12.continuous.tendsto g).comp limit)
abbrev SupremumLimitsOfContinuousMapsConvergePointwise := @p129_l10

def ramp (n : ℕ) : C(Segment, ℝ) :=
  ⟨fun x => max (1 - height n * x.val) 0, by fun_prop⟩

theorem example_7_7_5_formula (n : ℕ) (x : Segment) :
    ramp n x = if x.val < reciprocal n then 1 - height n * x.val else 0 := by
  have positive := heightPositive n
  change max (1 - height n * x.val) 0 =
    if x.val < 1 / height n then 1 - height n * x.val else 0
  split
  · rename_i before
    rw [lt_div_iff₀ positive, mul_comm x.val] at before
    exact max_eq_left (sub_nonneg.mpr before.le)
  rename_i after
  rw [lt_div_iff₀ positive, mul_comm x.val] at after
  exact max_eq_right (sub_nonpos.mpr (le_of_not_gt after))
abbrev ContinuousRampsHaveSpecifiedCutoffs := example_7_7_5_formula

theorem p129_l22 : ramp 6 ⟨0, le_rfl, zero_le_one⟩ = 1 ∧
    ramp 6 ⟨1/7, by norm_num, by norm_num⟩ = 0 ∧ ramp 6 ⟨1, zero_le_one, le_rfl⟩ = 0 := by
  norm_num [example_7_7_5_formula, reciprocal, height]
abbrev SeventhRampInterceptCutoffAndEndpoint := p129_l22

theorem example_7_7_5_area (n : ℕ) : areaGap (ramp n) 0 = reciprocal n / 2 := by
  have positive := heightPositive n
  obtain ⟨left, right⟩ := reciprocalBounds n
  have continuous := gapContinuous (ramp n) 0
  have before : EqOn (pointGap (ramp n) 0) (fun t => 1 - height n * t)
      (Ioo 0 (reciprocal n)) := by
    intro t inside
    have point : clamp t = ⟨t, inside.1.le, inside.2.le.trans right⟩ :=
      projIcc_of_mem zero_le_one ⟨inside.1.le, inside.2.le.trans right⟩
    have small := (lt_div_iff₀ positive).mp (show t < 1 / height n from inside.2)
    simp [pointGap, point, example_7_7_5_formula, inside.2,
      abs_of_nonneg (by nlinarith : 0 ≤ 1 - height n * t)]
  have after : EqOn (pointGap (ramp n) 0) (fun _ => 0) (Ioo (reciprocal n) 1) := by
    intro t inside
    have point : clamp t = ⟨t, left.le.trans inside.1.le, inside.2.le⟩ :=
      projIcc_of_mem zero_le_one ⟨left.le.trans inside.1.le, inside.2.le⟩
    simp [pointGap, point, example_7_7_5_formula, inside.1.not_gt]
  have linear : Continuous (fun t : ℝ => height n * t) := by fun_prop
  rw [areaGap, ← intervalIntegral.integral_add_adjacent_intervals
    (continuous.intervalIntegrable 0 (reciprocal n)) (continuous.intervalIntegrable (reciprocal n) 1),
    intervalIntegral.integral_congr_Ioo_of_le left.le before,
    intervalIntegral.integral_congr_Ioo_of_le right after,
    intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ))
      (continuous_const.intervalIntegrable _ _) (linear.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul (height n) (fun t => t), integral_id]
  simp [reciprocal, height]
  <;> field_simp
  <;> ring
abbrev RampIntegralErrorEqualsHalfTheBase := example_7_7_5_area

theorem example_7_7_5_area_limit : convergesFor exercise_1_13_a.toSpace ramp 0 := by
  apply (@theorem_6_1_4 _ exercise_1_13_a.toSpace ramp 0).mpr
  change Tendsto (fun n => areaGap (ramp n) 0) atTop (𝓝 0)
  simpa only [example_7_7_5_area, zero_div] using example_6_1_7.div_const 2
abbrev RampsConvergeToZeroInIntegralDistance := example_7_7_5_area_limit

def leftMark (x : Segment) : ℝ := if x.val = 0 then 1 else 0

theorem example_7_7_5_pointwise : PointwiseLimit (fun n x => ramp n x) leftMark := by
  intro x
  apply tendsto_const_nhds.congr'
  by_cases zero : x.val = 0
  · exact Eventually.of_forall fun n => by
      simp [leftMark, zero, example_7_7_5_formula, (reciprocalBounds n).1]
  filter_upwards [example_6_1_7.eventually (gt_mem_nhds (lt_of_le_of_ne x.property.1 (Ne.symm zero)))]
    with n small
  simp [leftMark, zero, example_7_7_5_formula, small.not_gt]
abbrev RampsConvergePointwiseToLeftEndpointIndicator := example_7_7_5_pointwise

theorem p129_l35 : ¬ PointwiseLimit (fun n x => ramp n x) (fun _ => 0) := by
  intro limit
  have equality := tendsto_nhds_unique (example_7_7_5_pointwise ⟨0, le_rfl, zero_le_one⟩)
    (limit ⟨0, le_rfl, zero_le_one⟩)
  norm_num [leftMark] at equality
abbrev IntegralLimitFailsAtTheLeftEndpoint := p129_l35

theorem p129_l36 : BoundedFunction leftMark ∧ ¬ Continuous leftMark := by
  refine ⟨(isBounded_Icc 0 1).subset ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    unfold leftMark
    split <;> norm_num
  intro continuous
  let approach (n : ℕ) : Segment := ⟨reciprocal n, (reciprocalBounds n).1.le, (reciprocalBounds n).2⟩
  have limit : Tendsto approach atTop (𝓝 (⟨0, le_rfl, zero_le_one⟩ : Segment)) :=
    tendsto_subtype_rng.mpr example_6_1_7
  have zero : Tendsto (leftMark ∘ approach) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
      simp [Function.comp_def, leftMark, approach, (reciprocalBounds n).1.ne'])
  have equality := tendsto_nhds_unique zero ((continuous.tendsto _).comp limit)
  norm_num [leftMark] at equality
abbrev PointwiseRampLimitBoundedButDiscontinuous := p129_l36

theorem exercise_7_7 : ¬ ∃ g, Tendsto (asBounded ∘ ramp) atTop (𝓝 g) := by
  rintro ⟨g, limit⟩
  have uniform := (note_7_7_7_bounded _ _).mpr limit
  have equality : g.val = leftMark := uniqueUniform example_7_7_5_pointwise uniform
  obtain ⟨n, small⟩ := (uniform.2.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))).exists
  let x : Segment := ⟨reciprocal n / 2, (half_pos (reciprocalBounds n).1).le,
    (half_lt_self (reciprocalBounds n).1).le.trans (reciprocalBounds n).2⟩
  have value : ramp n x = 1/2 := by
    rw [example_7_7_5_formula, if_pos (show x.val < reciprocal n from
      half_lt_self (reciprocalBounds n).1)]
    dsimp [x, reciprocal, height]
    field_simp
    <;> ring
  have near : dist (ramp n x) (g.val x) < 1/2 := (errorAt uniform n x).trans_lt small
  have positive : 0 < x.val := half_pos (reciprocalBounds n).1
  norm_num [value, equality, leftMark, positive.ne', Real.dist_eq] at near
abbrev RampsDoNotConvergeInBoundedFunctionSpace := exercise_7_7

end OSearcoid.MetricSpaces.Chapter07
