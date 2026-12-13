import Bruckner.ElementaryRealAnalysis.Chapter08.FiniteImproper
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! §8.4, pp. 503–505. For the picture the nth cut is ((1/2)^n)^2.
The inverse square root is only sampled on the positive side of zero. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

def p525_l16 (x : ℝ) : ℝ := 1 / Real.sqrt x

abbrev InverseSquareRoot := p525_l16

theorem rootBlowsUp : Tendsto InverseSquareRoot (𝓝[>] 0) atTop := by
  change Tendsto (fun x : ℝ => 1 / Real.sqrt x) (𝓝[>] 0) atTop
  simpa only [Function.comp_def, Real.sqrt_inv, one_div] using
    Real.tendsto_sqrt_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))

theorem unboundedOfInfiniteLimit {f : ℝ → ℝ} {a : ℝ} (hf : Tendsto f (𝓝[>] a) atTop) :
    UnboundedFromRight f a := by
  intro δ hδ M
  obtain ⟨x, hx, hm⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (lt_add_of_pos_right a hδ))).and (hf.eventually (eventually_gt_atTop M))).exists
  exact ⟨x, hx, hm.trans_le (le_abs_self _)⟩

theorem infiniteLimitDiscontinuous {f : ℝ → ℝ} {a b c : ℝ} (ha : a ≤ c) (hb : c < b)
    (hf : Tendsto f (𝓝[>] c) atTop) : ¬ ContinuousWithinAt f (Icc a b) c := by
  intro hc
  have h : Tendsto f (𝓝[>] c) (𝓝 (f c)) := hc.tendsto.mono_left
    (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hb) fun _ hx =>
      ⟨ha.trans hx.1.le, hx.2.le⟩))
  obtain ⟨x, hx, hx'⟩ := ((h.eventually (gt_mem_nhds (lt_add_one (f c)))).and
    (hf.eventually (eventually_gt_atTop (f c + 1)))).exists
  exact (not_lt_of_ge hx'.le) hx

theorem p525_l20 :
    ContinuousOn InverseSquareRoot (Ioc 0 1) ∧
    ¬ ContinuousWithinAt InverseSquareRoot (Icc 0 1) 0 ∧
    UnboundedFromRight InverseSquareRoot 0 ∧ ¬ RiemannIntegrable InverseSquareRoot 0 1 := by
  have hu := unboundedOfInfiniteLimit rootBlowsUp
  refine ⟨continuousOn_const.div continuousOn_id.sqrt
    (fun _ hx => (Real.sqrt_pos.2 hx.1).ne'),
    infiniteLimitDiscontinuous le_rfl zero_lt_one rootBlowsUp, hu, exercise_8_2_14 ?_⟩
  rintro ⟨M, hM⟩
  obtain ⟨x, hx, h⟩ := hu 1 zero_lt_one M
  rw [zero_add] at hx
  exact h.not_ge (hM x ⟨hx.1.le, hx.2.le⟩)

abbrev IsolatedRootSingularityPrecludesTaggedIntegration := p525_l20

theorem positiveRootIntegral {t b : ℝ} (ht : 0 < t) (htb : t ≤ b) :
    (∫ x in t..b, InverseSquareRoot x) = 2 * Real.sqrt b - 2 * Real.sqrt t := by
  have hc : ContinuousOn InverseSquareRoot (Icc t b) :=
    continuousOn_const.div continuousOn_id.sqrt fun _ hx =>
      (Real.sqrt_pos.2 (ht.trans_le hx.1)).ne'
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun x => 2 * Real.sqrt x)
    htb (continuousOn_const.mul continuousOn_id.sqrt) ?_
    (ContinuousOn.intervalIntegrable_of_Icc htb hc)
  intro x hx
  have hx' := ht.trans hx.1
  have hs := (Real.sqrt_pos.2 hx').ne'
  convert! (Real.hasDerivAt_sqrt hx'.ne').const_mul (2 : ℝ) using 1
  unfold InverseSquareRoot p525_l16
  field_simp [hs] <;> ring

theorem p525_l27 :
    ContinuousOn (fun t => 2 - 2 * Real.sqrt t) (Icc (0 : ℝ) 1) ∧
    (2 : ℝ) - 2 * Real.sqrt 0 = 2 ∧
    ∀ t ∈ Ioc (0 : ℝ) 1, (∫ x in t..1, InverseSquareRoot x) = 2 - 2 * Real.sqrt t := by
  refine ⟨continuousOn_const.sub (continuousOn_const.mul continuousOn_id.sqrt), by simp, ?_⟩
  intro t ht
  simpa only [Real.sqrt_one, mul_one] using positiveRootIntegral ht.1 ht.2

abbrev RootTruncationContinuousExtension := p525_l27

theorem p525_l30 {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasCauchyIntegral InverseSquareRoot t 1 (2 - 2 * Real.sqrt t) := by
  rw [← p525_l27.2.2 t ⟨ht.1, ht.2.le⟩]
  exact leftTruncation p525_l20.1 ht

abbrev ProperIntegralOfInverseSquareRoot := @p525_l30

theorem p525_l37 : HasSingularLeftIntegral InverseSquareRoot 0 1 2 := by
  refine ⟨p525_l20.2.2.1, p525_l20.1, zero_lt_one, ?_⟩
  have h : Tendsto (fun t => 2 - 2 * Real.sqrt t) (𝓝[>] 0) (𝓝 2) := by
    have hc : Continuous (fun t => 2 - 2 * Real.sqrt t) :=
      continuous_const.sub (continuous_const.mul Real.continuous_sqrt)
    simpa only [p525_l27.2.1] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact (p525_l27.2.2 t ⟨ht.1, ht.2.le⟩).symm

abbrev ImproperInverseSquareRootIntegralIsTwo := p525_l37

theorem p526_l14 {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 / 2 : ℝ)) = InverseSquareRoot x := by
  rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, InverseSquareRoot, p525_l16, one_div]

abbrev NegativeHalfPowerIsInverseSquareRoot := @p526_l14

theorem figure_8_3_cuts :
    Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n) ^ 2) atTop (𝓝[>] 0) ∧
    ∀ n : ℕ, InverseSquareRoot (((1 / 2 : ℝ) ^ n) ^ 2) = 2 ^ n := by
  constructor
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).pow 2
    · exact pow_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n) _
  · intro n
    rw [InverseSquareRoot, p525_l16, Real.sqrt_sq (by positivity), one_div, one_div,
      inv_pow, inv_inv]

abbrev RootStripCutsApproachZeroAndHeightsDouble := figure_8_3_cuts

theorem figure_8_3_strips (n : ℕ) :
    HasCauchyIntegral InverseSquareRoot (((1 / 2 : ℝ) ^ (n + 1)) ^ 2)
      (((1 / 2 : ℝ) ^ n) ^ 2) ((1 / 2 : ℝ) ^ n) := by
  let r := (1 / 2 : ℝ) ^ n
  have hr : 0 < r := pow_pos (by norm_num) _
  rw [pow_succ (1 / 2 : ℝ) n]
  change HasCauchyIntegral InverseSquareRoot ((r * (1 / 2)) ^ 2) (r ^ 2) r
  have hp : 0 < (r * (1 / 2)) ^ 2 := by positivity
  have hl : (r * (1 / 2)) ^ 2 < r ^ 2 := by nlinarith [sq_pos_of_pos hr]
  have hc : ContinuousOn InverseSquareRoot (Icc ((r * (1 / 2)) ^ 2) (r ^ 2)) :=
    continuousOn_const.div continuousOn_id.sqrt fun _ hx =>
      (Real.sqrt_pos.2 (hp.trans_le hx.1)).ne'
  apply (definition_8_2_iff hl hc).2
  rw [positiveRootIntegral hp hl.le, Real.sqrt_sq hr.le, Real.sqrt_sq (by positivity)]
  ring

abbrev GeometricAreasOfAllRootStrips := figure_8_3_strips

theorem figure_8_3 :
    (0 : ℝ) < 1 / 64 ∧ (1 : ℝ) / 64 < 1 / 16 ∧ (1 : ℝ) / 16 < 1 / 4 ∧ (1 : ℝ) / 4 < 1 ∧
    HasCauchyIntegral InverseSquareRoot (1 / 4) 1 1 ∧
    HasCauchyIntegral InverseSquareRoot (1 / 16) (1 / 4) (1 / 2) ∧
    HasCauchyIntegral InverseSquareRoot (1 / 64) (1 / 16) (1 / 4) ∧
    HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 ∧ HasSingularLeftIntegral InverseSquareRoot 0 1 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_,
    hasSum_geometric_two, p525_l37⟩
  · convert figure_8_3_strips 0 using 1 <;> norm_num
  · convert figure_8_3_strips 1 using 1 <;> norm_num
  · convert figure_8_3_strips 2 using 1 <;> norm_num

abbrev ThreeRootStripsAndTheirGeometricTotal := figure_8_3

theorem p527_l30 : CauchyLeftAbsolutelyConverges InverseSquareRoot 0 1 :=
  p527_l29 p525_l37.2 (fun _ _ => one_div_nonneg.mpr (Real.sqrt_nonneg _))

abbrev AbsoluteConvergenceOfInverseSquareRoot := p527_l30

theorem exercise_8_4_1 : HasSingularRightIntegral (fun x => InverseSquareRoot (-x)) (-1) 0 2 := by
  refine ⟨?_, reflectLeftLimit ?_⟩
  · intro δ hδ M
    obtain ⟨x, hx, hm⟩ := p525_l37.1 δ hδ M
    refine ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
    simpa only [neg_neg] using hm
  · simpa only [neg_zero, neg_neg] using p525_l37.2

abbrev ReflectedRootAtTheRightEndpoint := exercise_8_4_1

theorem exercise_8_4_2 :
    HasSingularInteriorIntegral (fun x => InverseSquareRoot |x|) (-1) 0 1 4 := by
  refine ⟨?_, 2, 2, rightLimitCongr exercise_8_4_1.2 ?_, leftLimitCongr p525_l37.2 ?_, by norm_num⟩
  · intro u v hu hv M
    obtain ⟨x, hx, hm⟩ := p525_l37.1 (min v 1) (lt_min hv zero_lt_one) M
    rw [zero_add] at hx
    obtain ⟨hxv, hx1⟩ := lt_min_iff.mp hx.2
    refine ⟨x, ⟨hu.trans hx.1, hxv⟩, ⟨by linarith [hx.1], hx1.le⟩, hx.1.ne', ?_⟩
    simpa only [abs_of_pos hx.1] using hm
  · intro x hx
    dsimp only
    rw [abs_of_neg hx.2]
  · intro x hx
    dsimp only
    rw [abs_of_pos hx.1]

abbrev InteriorRootWithIndependentLimits := exercise_8_4_2

end

end Bruckner.ElementaryRealAnalysis.Chapter08
