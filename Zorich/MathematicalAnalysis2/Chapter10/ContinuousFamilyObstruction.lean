import Zorich.MathematicalAnalysis2.Chapter10.SmoothFixedPointFamily
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology Metric Chapter09

namespace NarrowRamp

abbrev Interval := Icc (0 : ℝ) 1
abbrev Curves := C(Interval, ℝ)

def width (t : ℝ) := min (1/2 : ℝ) |t|
def left : Interval := ⟨0, le_rfl, zero_le_one⟩
def tip (t : ℝ) : Interval :=
  ⟨width t, le_min (by norm_num) (abs_nonneg t), (min_le_left _ _).trans (by norm_num)⟩

@[simp] theorem widthZero : width 0 = 0 := by norm_num [width]
@[simp] theorem tipZero : tip 0 = left := Subtype.ext widthZero
theorem positive {t : ℝ} (h : t ≠ 0) : 0 < width t := lt_min (by norm_num) (abs_pos.mpr h)

-- For t ≠ 0 the ramp starts at −1 and reaches 1 at s = width t.
-- At t = 0 its coefficient below vanishes.
def ramp (t : ℝ) : Curves :=
  ⟨fun s => max (-1) (min 1 (2 * s.val / width t - 1)), by fun_prop⟩

theorem bounded (t : ℝ) (s : Interval) : ‖ramp t s‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem atLeft (t : ℝ) : ramp t left = -1 := by norm_num [ramp, left]

theorem atTip {t : ℝ} (h : t ≠ 0) : ramp t (tip t) = 1 := by
  have twice : 2 * width t / width t = 2 := mul_div_cancel_right₀ _ (positive h).ne'
  change max (-1 : ℝ) (min 1 (2 * width t / width t - 1)) = 1
  norm_num [twice]

def amplitude (z : ℝ × Curves) : ℝ :=
  (1 - width z.1) * ((z.2 (tip z.1) - z.2 left) / 2) + width z.1

def family (z : ℝ × Curves) : Curves := amplitude z • ramp z.1

@[simp] theorem amplitudeZero (x : Curves) : amplitude (0,x) = 0 := by simp [amplitude]
@[simp] theorem familyZero (x : Curves) : family (0,x) = 0 := by simp [family]

-- Multiplication by the amplitude suppresses the discontinuity
-- of the ramps at zero, even as the input curve varies.
theorem joint : Continuous family := by
  have widths : Continuous width := by unfold width; fun_prop
  have tips : Continuous tip := widths.subtype_mk _
  have scale : Continuous amplitude := by unfold amplitude; fun_prop
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_iff_continuousAt.mpr
  rintro ⟨⟨t,x⟩,s⟩
  change ContinuousAt (fun z : (ℝ × Curves) × Interval =>
    amplitude z.1 * ramp z.1.1 z.2) ((t,x),s)
  by_cases h : t = 0
  · subst t
    rw [ContinuousAt, amplitudeZero, zero_mul]
    refine squeeze_zero_norm ?_ (show Tendsto (fun z : (ℝ × Curves) × Interval =>
      ‖amplitude z.1‖) (𝓝 ((0,x),s)) (𝓝 0) from ?_)
    · intro z
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (bounded _ _)
    · have limit := (scale.comp continuous_fst).continuousAt
        (x := ((0,x),s))
      simpa [ContinuousAt] using limit.norm
  · change ContinuousAt (fun z : (ℝ × Curves) × Interval =>
      amplitude z.1 * max (-1) (min 1 (2 * z.2.val / width z.1.1 - 1))) ((t,x),s)
    have nonzero : width t ≠ 0 := (positive h).ne'
    fun_prop

theorem contracts (t : ℝ) : definition_9_7_2 (fun x => family (t,x)) := by
  by_cases h : t = 0
  · subst t
    exact ⟨1/2, by norm_num, by norm_num, fun x y => by simp⟩
  have small : width t ≤ 1 / 2 := min_le_left _ _
  have factor : 0 < 1 - width t := by linarith
  refine ⟨1 - width t, factor, sub_lt_self _ (positive h), ?_⟩
  intro x y
  change dist (family (t,x)) (family (t,y)) ≤ (1 - width t) * dist x y
  unfold family
  rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul]
  have size : ‖ramp t‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr (bounded t)
  refine (mul_le_of_le_one_right (norm_nonneg _) size).trans ?_
  have difference : amplitude (t,x) - amplitude (t,y) =
      (1 - width t) * (((x-y) (tip t) - (x-y) left) / 2) := by
    simp only [amplitude, ContinuousMap.sub_apply]
    ring
  rw [difference, norm_mul, Real.norm_of_nonneg factor.le]
  apply mul_le_mul_of_nonneg_left _ factor.le
  rw [norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have estimate := (norm_sub_le ((x-y) (tip t)) ((x-y) left)).trans
    (add_le_add ((x-y).norm_coe_le_norm _) ((x-y).norm_coe_le_norm _))
  linarith

theorem fixedRamp {t : ℝ} (h : t ≠ 0) : family (t,ramp t) = ramp t := by
  have unit : amplitude (t,ramp t) = 1 := by
    simp only [amplitude, atLeft, atTip h]
    ring
  rw [family, unit, one_smul]

theorem jump (a : ℝ → Curves) (fixed : ∀ t, family (t,a t) = a t) :
    ¬ ContinuousAt a 0 := by
  intro continuous
  have center : a 0 = 0 := (fixed 0).symm.trans (familyZero _)
  obtain ⟨δ, positiveRadius, close⟩ :=
    Metric.continuousAt_iff.mp continuous 1 zero_lt_one
  let t := δ / 2
  have ht : 0 < t := half_pos positiveRadius
  have near : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    exact half_lt_self positiveRadius
  obtain ⟨_, contraction⟩ := contracts t
  have value : a t = ramp t := p052_l29 contraction (fixed t) (fixedRamp ht.ne')
  have limit := close near
  rw [value, center, dist_zero_right] at limit
  have impossible := ((ramp t).norm_coe_le_norm left).trans_lt limit
  norm_num [atLeft] at impossible

end NarrowRamp
open NarrowRamp

-- PDF 122:16–21. If order zero is included and the contraction
-- factors may vary, the conclusion fails even on the real line.
theorem exercise_10_7_4_b_zero_obstruction :
    CompleteSpace Curves ∧ Continuous family ∧
      (∀ t, definition_9_7_2 (fun x => family (t,x))) ∧
      (∀ t, ∃! x, family (t,x) = x) ∧
      ¬ ∃ a : ℝ → Curves, Continuous a ∧ ∀ t, family (t,a t) = a t := by
  refine ⟨inferInstance, joint, contracts, ?_, ?_⟩
  · intro t
    obtain ⟨_, contraction⟩ := contracts t
    obtain ⟨x, fixed, unique, _⟩ := theorem_9_7_corrected contraction
    exact ⟨x, fixed, unique⟩
  · rintro ⟨a, continuous, fixed⟩
    exact jump a fixed continuous.continuousAt

abbrev PointwiseContractionsCanHaveDiscontinuousFixedPoints :=
  exercise_10_7_4_b_zero_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
