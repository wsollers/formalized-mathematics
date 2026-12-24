import Tao.Analysis2.Chapter03.CosineOscillation
import Tao.Analysis2.Chapter03.DerivativeSeries
import Tao.Analysis1.Chapter05.Bounds

/-! Example 3.7.4, Exercise 4.7.10(c,d). A grid interval trapping a fixed
point has unbounded chord slopes as the scale increases (PDF 71, 106). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Filter Set Topology Tao.Analysis1.Chapter10 Tao.Analysis1.Chapter11
  Tao.Analysis1.Chapter07

theorem p106_l28 (x : ℝ) (m : ℕ) :
    ∃ j : ℤ, gridPoint m j ≤ x ∧ x ≤ gridPoint m (j+1) := by
  obtain ⟨j,⟨hl,hu⟩,_⟩ := Tao.Analysis1.Chapter05.exercise_5_4_3 ((32:ℝ)^m*x)
  rw [mul_comm] at hl hu
  refine ⟨j,(div_le_iff₀ (by positivity)).mpr hl,(le_div_iff₀ (by positivity)).mpr ?_⟩
  simpa only [Int.cast_add,Int.cast_one] using hu.le

abbrev TrapPointBetweenGridNeighbors := p106_l28

theorem localSlopeBound {f : ℝ → ℝ} {x L : ℝ} (h : HasSlope univ f x L) :
    ∃ δ > 0, ∀ y, |y-x| ≤ δ → |f y - f x| ≤ (1+|L|)*|y-x| := by
  obtain ⟨δ,hδ,he⟩ := (proposition_10_1_7 h.1 h.2.1).mp h 1 zero_lt_one
  refine ⟨δ,hδ,fun y hy => ?_⟩
  rw [show f y - f x = f y - (f x + L*(y-x)) + L*(y-x) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,add_mul]
  exact add_le_add (he y (mem_univ _) hy) le_rfl

theorem exercise_4_7_10_c (x : ℝ) : ¬ DifferentiableHere univ WeierstrassFunction x := by
  rintro ⟨L,hL⟩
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
    ∀ x, ¬ DifferentiableHere univ WeierstrassFunction x :=
  ⟨exercise_4_7_10_a.1,exercise_4_7_10_a.2,exercise_4_7_10_c⟩

abbrev ContinuousNowhereDifferentiable := example_3_7_4

def cosineSlope (n : ℕ) (x : ℝ) :=
  (1/4 : ℝ)^n * (-Real.sin (32^n * Real.pi * x) * (32^n * Real.pi))

theorem cosineTermSlope (n : ℕ) (x : ℝ) : HasDerivAt (cosineTerm n) (cosineSlope n x) x := by
  have h : HasDerivAt (fun t : ℝ => 32^n * Real.pi * t) (32^n * Real.pi) x := by
    simpa using (hasDerivAt_id' x).const_mul (32^n * Real.pi)
  exact h.cos.const_mul _

theorem exercise_4_7_10_d {a b : ℝ} (hab : a < b) :
    ¬ Absolute (normTerms (fun n (x : ↥(Icc a b)) => cosineSlope n x)) := by
  intro hs
  obtain ⟨x,hx,hy⟩ := exists_between hab
  have hm : x ∈ Icc a b := ⟨hx.le,hy.le⟩
  have hd (n : ℕ) (_ : 0 < n) : Antiderivative (Icc a b) (cosineSlope n) (cosineTerm n) :=
    fun y h => definition_10_1_1_iff.mpr
      ⟨h,closedCluster hab h,(cosineTermSlope n y).hasDerivWithinAt⟩
  have hc (n : ℕ) (_ : 0 < n) : ContinuousOn (cosineSlope n) (Icc a b) := by
    unfold cosineSlope
    fun_prop
  have hp := p065_l59 exercise_4_7_10_a.1
  obtain ⟨f,g,hf,_,hg⟩ := derivativeSeriesOnSet hd hc hs hm ⟨_,remark_3_5_3.mp hp x⟩
  have he : EqOn f WeierstrassFunction (Icc a b) := fun y h =>
    proposition_1_1_20 example_1_1_4 (p065_l59 hf ⟨y,h⟩) (hp y)
  apply exercise_4_7_10_c x
  exact ⟨g x,wholeD.mpr (((withinD (hg x hm)).congr_of_mem (fun _ h => (he h).symm) hm).hasDerivAt
    (Icc_mem_nhds hx hy))⟩

abbrev DerivativeNormSeriesDivergesOnEverySegment := @exercise_4_7_10_d

end

end Tao.Analysis2.Chapter03
