import OSearcoid.MetricSpaces.Chapter06.Cauchy
import OSearcoid.MetricSpaces.Chapter01.IntegralDistance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Piecewise

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter06

open Set Filter MeasureTheory Chapter01 Chapter02
open scoped Topology Interval

def height (n : ℕ) : ℝ := (n : ℝ)+1
def cutoff (n : ℕ) : ℝ := 1 / height n ^ 2
def singular (t : ℝ) := (√t)⁻¹
def p112_l37 (n : ℕ) (t : ℝ) := if t ≤ cutoff n then t * height n ^ 3 else singular t
abbrev TruncatedProfile := p112_l37

theorem heightPositive (n : ℕ) : 0 < height n := by unfold height; positivity

theorem cutBounds (n : ℕ) : cutoff n ∈ Ioc (0 : ℝ) 1 := by
  have positive := heightPositive n
  have one : 1 ≤ height n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  exact ⟨by unfold cutoff; positivity,
    (div_le_iff₀ (by positivity : 0 < height n ^ 2)).mpr (by nlinarith)⟩

theorem cutAntitone : Antitone cutoff := by
  intro i j later
  have positive := heightPositive i
  have order : height i ≤ height j := by unfold height; gcongr
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ positive.le order 2)

theorem rootCut (n : ℕ) : √(cutoff n) = 1 / height n := by
  rw [cutoff, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (heightPositive n).le]

theorem p112_l41 (n : ℕ) : cutoff n * height n ^ 3 = height n ∧ singular (cutoff n) = height n := by
  have positive := heightPositive n
  constructor
  · unfold cutoff; field_simp
  rw [singular, rootCut, one_div, inv_inv]
abbrev LinearAndSingularPiecesMeetAtThePeak := p112_l41

theorem leftProfile (n : ℕ) {t : ℝ} (small : t ≤ cutoff n) :
    TruncatedProfile n t = t * height n ^ 3 := if_pos small

theorem rightProfile (n : ℕ) {t : ℝ} (large : cutoff n ≤ t) :
    TruncatedProfile n t = singular t := by
  rcases large.eq_or_lt with rfl | strict
  · exact (leftProfile n le_rfl).trans ((p112_l41 n).1.trans (p112_l41 n).2.symm)
  exact if_neg strict.not_ge

theorem example_6_8_6_continuous (n : ℕ) : Continuous (TruncatedProfile n) := by
  unfold TruncatedProfile p112_l37
  apply continuous_if
  · intro t boundary
    change t ∈ frontier (Iic (cutoff n)) at boundary
    rw [frontier_Iic, mem_singleton_iff] at boundary
    subst t
    exact (p112_l41 n).1.trans (p112_l41 n).2.symm
  · exact (continuous_id.mul continuous_const).continuousOn
  apply continuousOn_id.sqrt.inv₀
  intro t member
  have lower : cutoff n ≤ t := closure_minimal
    (show {t | ¬ t ≤ cutoff n} ⊆ Ici (cutoff n) from fun _ h => (not_le.mp h).le)
    isClosed_Ici member
  exact (Real.sqrt_pos.mpr ((cutBounds n).1.trans_le lower)).ne'
abbrev TruncationsAreContinuousThroughTheJoin := example_6_8_6_continuous

def approximation (n : ℕ) : C(Segment, ℝ) :=
  ⟨fun t => TruncatedProfile n t, (example_6_8_6_continuous n).comp continuous_subtype_val⟩

theorem p112_l48 :
    TruncatedProfile 1 0 = 0 ∧ TruncatedProfile 1 (1/4) = 2 ∧ TruncatedProfile 1 1 = 1 ∧
    (∀ t ∈ Icc (0 : ℝ) (1/4), TruncatedProfile 1 t = 8*t) ∧
    ∀ t ∈ Icc (1/4 : ℝ) 1, TruncatedProfile 1 t = singular t := by
  have threshold : cutoff 1 = 1/4 := by norm_num [cutoff, height]
  refine ⟨by rw [leftProfile 1 (cutBounds 1).1.le]; ring,
    by rw [← threshold, leftProfile 1 le_rfl, (p112_l41 1).1]; norm_num [height],
    by rw [rightProfile 1 (cutBounds 1).2]; simp [singular], ?_, ?_⟩
  · intro t inside
    rw [leftProfile 1 (threshold.symm ▸ inside.2)]
    norm_num [height]; ring
  exact fun _ inside => rightProfile _ (threshold.trans_le inside.1)
abbrev SecondTruncationGraphBranchesAndMarkedValues := p112_l48

theorem p112_l49 {k m : ℕ} (later : k < m) (t : ℝ) (inside : t ∈ Icc (0 : ℝ) 1) :
    TruncatedProfile m t - TruncatedProfile k t =
      if cutoff k ≤ t then 0 else if cutoff m < t then singular t - t*height k^3
      else t*(height m^3 - height k^3) := by
  split
  · rename_i large
    rw [rightProfile m ((cutAntitone later.le).trans large), rightProfile k large, sub_self]
  rename_i small
  rw [leftProfile k (not_le.mp small).le]
  split
  · rename_i middle
    rw [rightProfile m middle.le]
  rename_i tiny
  rw [leftProfile m (not_lt.mp tiny), mul_sub]
abbrev ThreeRegionsOfTheTruncationDifference := @p112_l49

theorem belowSingularity (n : ℕ) {t : ℝ} (positive : 0 < t) : TruncatedProfile n t ≤ singular t := by
  rcases le_total (cutoff n) t with large | small
  · exact (rightProfile _ large).le
  rw [leftProfile n small]
  have heightPos := heightPositive n
  calc
    t*height n^3 ≤ cutoff n*height n^3 := mul_le_mul_of_nonneg_right small (by positivity)
    _ = singular (cutoff n) := (p112_l41 n).1.trans (p112_l41 n).2.symm
    _ ≤ singular t := by
      simpa only [singular, one_div] using one_div_le_one_div_of_le
        (Real.sqrt_pos.mpr positive) (Real.sqrt_le_sqrt small)

theorem p113_l03 {k m : ℕ} (later : k ≤ m) {t : ℝ} (nonneg : 0 ≤ t) :
    TruncatedProfile k t ≤ TruncatedProfile m t := by
  rcases le_total (cutoff m) t with large | small
  · rw [rightProfile m large]
    exact belowSingularity k ((cutBounds m).1.trans_le large)
  rw [leftProfile m small, leftProfile k (small.trans (cutAntitone later))]
  have order : height k ≤ height m := by unfold height; gcongr
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (heightPositive k).le order 3) nonneg
abbrev TruncationsIncreasePointwise := @p113_l03

theorem singularPower {t : ℝ} (nonneg : 0 ≤ t) : t ^ (-(1/2 : ℝ)) = singular t := by
  rw [Real.rpow_neg nonneg, ← Real.sqrt_eq_rpow, singular]

theorem singularIntegrable {a b : ℝ} (left : 0 ≤ a) (order : a ≤ b) :
    IntervalIntegrable singular volume a b := by
  apply (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1/2 : ℝ))).congr_uIoo
  rw [uIoo_of_le order]
  exact fun _ inside => singularPower (left.trans inside.1.le)

theorem singularArea {a : ℝ} (nonneg : 0 ≤ a) (order : a ≤ 1) :
    (∫ t in a..1, singular t) = 2*(1-√a) := by
  rw [intervalIntegral.integral_congr_Ioo_of_le order
    (g := fun t : ℝ => t ^ (-(1/2 : ℝ))) (fun _ inside => (singularPower
      (nonneg.trans inside.1.le)).symm), integral_rpow (Or.inl (by norm_num)),
    show -(1/2 : ℝ)+1 = 1/2 by norm_num, Real.one_rpow, ← Real.sqrt_eq_rpow]
  ring

theorem truncationArea (n : ℕ) :
    (∫ t in (0 : ℝ)..1, TruncatedProfile n t) = 2 - 3/(2*height n) := by
  have positive := heightPositive n
  have left := (cutBounds n).1.le
  have right := (cutBounds n).2
  have continuous := example_6_8_6_continuous n
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous.intervalIntegrable 0 (cutoff n)) (continuous.intervalIntegrable (cutoff n) 1),
    intervalIntegral.integral_congr_Ioo_of_le left (g := fun t => t*height n^3)
      (fun _ inside => leftProfile n inside.2.le),
    intervalIntegral.integral_congr_Ioo_of_le right (g := singular)
      (fun _ inside => rightProfile n inside.1.le),
    intervalIntegral.integral_mul_const, integral_id, singularArea left right, rootCut, cutoff]
  field_simp
  <;> ring

theorem p113_l04 {k m : ℕ} (later : k ≤ m) :
    areaGap (approximation m) (approximation k) = 3/(2*height k) - 3/(2*height m) := by
  have equal : EqOn (pointGap (approximation m) (approximation k))
      (fun t => TruncatedProfile m t - TruncatedProfile k t) (Ioo 0 1) := by
    intro t inside
    have value : clamp t = ⟨t, inside.1.le, inside.2.le⟩ :=
      projIcc_of_mem zero_le_one (Ioo_subset_Icc_self inside)
    rw [pointGap, value]
    exact abs_of_nonneg (sub_nonneg.mpr (p113_l03 later inside.1.le))
  rw [areaGap, intervalIntegral.integral_congr_Ioo_of_le zero_le_one equal,
    intervalIntegral.integral_sub ((example_6_8_6_continuous m).intervalIntegrable _ _)
      ((example_6_8_6_continuous k).intervalIntegrable _ _), truncationArea, truncationArea]
  ring
abbrev ExactIntegralDistanceOfTwoTruncations := @p113_l04

theorem p113_l13 {r : ℝ} (positive : 0 < r) :
    ∃ k, 3 < 2*height k*r ∧ ∀ m ≥ k, areaGap (approximation m) (approximation k) < r := by
  obtain ⟨k, large⟩ := exists_nat_gt (3 / (2*r))
  have threshold : 3 < 2*height k*r := by
    unfold height
    nlinarith [(div_lt_iff₀ (by positivity : 0 < 2*r)).mp large]
  refine ⟨k, threshold, fun m later => ?_⟩
  have posK := heightPositive k
  have posM := heightPositive m
  rw [p113_l04 later]
  exact (sub_lt_self _ (by positivity : 0 < 3/(2*height m))).trans
    ((div_lt_iff₀ (by positivity)).mpr (by linarith))
abbrev ExplicitAreaTailRadiusEstimate := @p113_l13

theorem example_6_8_6_cauchy : cauchyFor exercise_1_13_a.toSpace approximation := by
  apply (@Metric.cauchySeq_iff' _ ℕ exercise_1_13_a.toSpace.toPseudoMetricSpace
    _ _ approximation).mpr
  intro r positive
  obtain ⟨k, _, near⟩ := p113_l13 positive
  exact ⟨k, near⟩
abbrev ContinuousTruncationsAreCauchyInAreaDistance := example_6_8_6_cauchy

end OSearcoid.MetricSpaces.Chapter06
