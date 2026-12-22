import OSearcoid.MetricSpaces.Chapter01.Examples
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.ContinuousMap.Basic

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter01
open MeasureTheory Set

def clamp (x : ℝ) : Segment := projIcc 0 1 zero_le_one x

theorem clampContinuous : Continuous clamp :=
  continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))

def pointGap (f g : C(Segment, ℝ)) (x : ℝ) := |f (clamp x) - g (clamp x)|

theorem gapContinuous (f g : C(Segment, ℝ)) : Continuous (pointGap f g) :=
  ((f.continuous.comp clampContinuous).sub (g.continuous.comp clampContinuous)).abs

def areaGap (f g : C(Segment, ℝ)) := ∫ x in (0 : ℝ)..1, pointGap f g x

theorem exercise_1_13_a : IsMetric areaGap := by
  have integrable (f g) : IntervalIntegrable (pointGap f g) volume 0 1 :=
    (gapContinuous f g).intervalIntegrable _ _
  constructor
  · intro f g; exact intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => abs_nonneg _)
  · intro f g
    constructor
    · intro zero
      apply ContinuousMap.ext
      intro t
      by_contra different
      have agree : clamp t = t := by simp [clamp]
      have positive : 0 < pointGap f g t := by
        rw [pointGap, agree]
        exact abs_pos.mpr (sub_ne_zero.mpr different)
      have comparison := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (f := fun _ => (0 : ℝ)) zero_lt_one continuousOn_const (gapContinuous f g).continuousOn
        (fun _ _ => abs_nonneg _) ⟨t.val, t.property, positive⟩
      rw [intervalIntegral.integral_zero] at comparison
      exact comparison.ne zero.symm
    rintro rfl; simp [areaGap, pointGap]
  · intro f g
    have symmetry : pointGap f g = pointGap g f := funext fun _ => abs_sub_comm _ _
    rw [areaGap, areaGap, symmetry]
  intro f g h
  unfold areaGap
  rw [← intervalIntegral.integral_add (integrable f g) (integrable g h)]
  apply intervalIntegral.integral_mono_on zero_le_one (integrable f h)
    ((integrable f g).add (integrable g h))
  exact fun x _ => abs_sub_le _ (g (clamp x)) _
abbrev IntegralMetricOnContinuousFunctions := exercise_1_13_a

theorem exercise_1_13_b :
    ∃ f g : ℝ → ℝ, ¬ Set.EqOn f g (Icc 0 1) ∧ IntervalIntegrable f volume 0 1 ∧
      IntervalIntegrable g volume 0 1 ∧ IntervalIntegrable (fun x => |f x - g x|) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, |f x - g x|) = 0 := by
  let spike : ℝ → ℝ := fun x => if x = 0 then 1 else 0
  have vanishes : Set.EqOn (fun _ => (0 : ℝ)) spike (Ioo 0 1) :=
    fun _ inside => (if_neg inside.1.ne').symm
  have gapZero : Set.EqOn (fun _ => (0 : ℝ)) (fun x => |spike x - 0|) (Ioo 0 1) := by
    intro x inside
    simp [spike, inside.1.ne']
  have integrable : IntervalIntegrable (fun _ => (0 : ℝ)) volume 0 1 := intervalIntegrable_const
  refine ⟨spike, fun _ => 0, ?_, integrable.congr_uIoo ?_, integrable, integrable.congr_uIoo ?_, ?_⟩
  · intro equal
    have impossible := equal (Set.left_mem_Icc.mpr zero_le_one)
    norm_num [spike] at impossible
  · simpa [Set.uIoo_of_le zero_le_one] using vanishes
  · simpa [Set.uIoo_of_le zero_le_one] using gapZero
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one gapZero.symm,
    intervalIntegral.integral_zero]
abbrev IntegrableSpikeCounterexample := exercise_1_13_b

end OSearcoid.MetricSpaces.Chapter01
