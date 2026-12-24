import Tao.Analysis2.Chapter03.CosineOscillation
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Example 3.7.4 and Exercise 4.7.10(c). A grid interval trapping a fixed
point has unbounded chord slopes as the scale increases (PDF 71, 106). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Filter Set Topology

theorem localSlopeBound {f : ℝ → ℝ} {x L : ℝ} (h : HasDerivAt f L x) :
    ∃ δ > 0, ∀ y, |y-x| ≤ δ → |f y - f x| ≤ (1+|L|)*|y-x| := by
  obtain ⟨r,hr,near⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp h) 1 zero_lt_one
  refine ⟨r / 2, half_pos hr, fun y hy => ?_⟩
  by_cases same : y = x
  · simp [same]
  have close : dist y x < r := by
    rw [Real.dist_eq]
    exact hy.trans_lt (half_lt_self hr)
  have estimate := near (show y ∈ ({x} : Set ℝ)ᶜ from same) close
  rw [Real.dist_eq] at estimate
  have small : |slope f x y| ≤ 1 + |L| := by
    rw [show slope f x y = (slope f x y - L) + L by ring]
    exact (abs_add_le ..).trans (add_le_add estimate.le le_rfl)
  rw [slope_def_field, abs_div] at small
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr same))).mp small

theorem exercise_4_7_10_c (x : ℝ) : ¬ DifferentiableAt ℝ WeierstrassFunction x := by
  intro differentiable
  let L := deriv WeierstrassFunction x
  have hL : HasDerivAt WeierstrassFunction L x := differentiable.hasDerivAt
  obtain ⟨δ,hδ,hb⟩ := localSlopeBound hL
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/32 by norm_num) (by norm_num)).eventually (gt_mem_nhds hδ)
  have large := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 8 by norm_num)).eventually
    (eventually_gt_atTop (1+|L|))
  obtain ⟨m,hm,hs,hl⟩ := ((eventually_gt_atTop (0 : ℕ)).and (small.and large)).exists
  change (1/32 : ℝ)^m < δ at hs
  change 1+|L| < (8:ℝ)^m at hl
  rw [div_pow,one_pow] at hs
  obtain ⟨j,hj,hj'⟩ := p106_l28 x m
  let p := gridPoint m j
  let q := gridPoint m (j+1)
  have step : q - p = 1 / (32 : ℝ)^m := gridStep m j
  have hx : p ≤ x := hj
  have hy : x ≤ q := hj'
  have h₁ := hb p (by rw [abs_of_nonpos (sub_nonpos.mpr hx)]; linarith)
  have h₂ := hb q (by rw [abs_of_nonneg (sub_nonneg.mpr hy)]; linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hx)] at h₁
  rw [abs_of_nonneg (sub_nonneg.mpr hy)] at h₂
  have upper : |WeierstrassFunction q - WeierstrassFunction p| ≤
      (1 + |L|) * (q-p) := by
    rw [show WeierstrassFunction q - WeierstrassFunction p =
      (WeierstrassFunction q - WeierstrassFunction x) -
      (WeierstrassFunction p - WeierstrassFunction x) by ring]
    exact (abs_sub ..).trans (by linarith)
  have hn := (exercise_4_7_10_b j m hm).trans upper
  rw [step] at hn
  have ha := mul_lt_mul_of_pos_right hl (show 0 < (1:ℝ)/32^m by positivity)
  rw [one_div,← div_eq_mul_inv,← div_eq_mul_inv,← div_pow (8:ℝ),
    show (8 : ℝ)/32 = 1/4 by norm_num] at ha
  rw [one_div ((32:ℝ)^m),← div_eq_mul_inv] at hn
  exact hn.not_gt ha

abbrev CosineSeriesNowhereDifferentiable := exercise_4_7_10_c

theorem example_3_7_4 :
    UniformSeries cosineTerm WeierstrassFunction ∧
    ContinuousIn RealDistance RealDistance WeierstrassFunction ∧
    ∀ x, ¬ DifferentiableAt ℝ WeierstrassFunction x :=
  ⟨exercise_4_7_10_a.1,exercise_4_7_10_a.2,exercise_4_7_10_c⟩

abbrev ContinuousNowhereDifferentiable := example_3_7_4

end

end Tao.Analysis2.Chapter03
