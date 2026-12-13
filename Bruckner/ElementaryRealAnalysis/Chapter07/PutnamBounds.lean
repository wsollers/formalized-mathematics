import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! §7.13, Problems 12–15 (PDF 496, printed 474). Notes 220–223
attribute them to the 1939, 1946, 1958 and 1962 Putnam competitions.
The highest derivative in each problem need only exist. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

variable {f : ℝ → ℝ}

private theorem putnam_second_deriv :
    iteratedDeriv 2 f = deriv (deriv f) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

theorem exercise_7_13_12 {a b x : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) (hdd : DifferentiableOn ℝ (deriv f) (Ioo a b))
    (hx : x ∈ Ioo a b) :
    ∃ ξ ∈ Ioo a b,
      ((f x - f a) / (x - a) - (f b - f a) / (b - a)) / (x - b) =
        1 / 2 * iteratedDeriv 2 f ξ := by
  let m := (f b - f a) / (b - a)
  let k := ((f x - f a) / (x - a) - m) / (x - b)
  -- Subtract the interpolating quadratic, leaving zeros at a, x and b.
  let g := fun t => f t - f a - m * (t - a) - k * (t - b) * (t - a)
  let q := fun t => deriv f t - m - (k * (t - a) + k * (t - b))
  have hm : m * (b - a) = f b - f a :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (hx.1.trans hx.2).ne')
  have hk : k * (x - b) = (f x - f a) / (x - a) - m :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hx.2.ne)
  have hga : g a = 0 := by simp [g]
  have hgb : g b = 0 := by simp [g, hm]
  have hgx : g x = 0 := by
    dsimp only [g]
    rw [hk, sub_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hx.1.ne'), sub_self]
  have hgc : ContinuousOn g (Icc a b) := by
    have ha : Continuous (fun t : ℝ => t - a) := continuous_id.sub continuous_const
    have hb : Continuous (fun t : ℝ => t - b) := continuous_id.sub continuous_const
    exact ((hc.sub (continuousOn_const (c := f a))).sub
      ((continuous_const (y := m)).mul ha).continuousOn).sub
      (((continuous_const (y := k)).mul hb).mul ha).continuousOn
  have hg (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt g (q t) t := by
    have ha := (hasDerivAt_id' t).sub_const a
    have hb := (hasDerivAt_id' t).sub_const b
    have ht' := hd.hasDerivAt (isOpen_Ioo.mem_nhds ht)
    exact (((ht'.sub_const (f a)).sub (ha.const_mul m)).sub
      ((hb.const_mul k).mul ha)).congr_deriv (by simp [q])
  have hq (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt q (iteratedDeriv 2 f t - 2 * k) t := by
    have ha := (hasDerivAt_id' t).sub_const a
    have hb := (hasDerivAt_id' t).sub_const b
    have ht' := hdd.hasDerivAt (isOpen_Ioo.mem_nhds ht)
    exact ((ht'.sub_const m).sub ((ha.const_mul k).add (hb.const_mul k))).congr_deriv
      (by rw [putnam_second_deriv]; ring)
  obtain ⟨u, hu, hqu⟩ := exists_hasDerivAt_eq_zero (f' := q) hx.1
    (hgc.mono (Icc_subset_Icc le_rfl hx.2.le)) (hga.trans hgx.symm)
    (fun t ht => hg t ⟨ht.1, ht.2.trans hx.2⟩)
  obtain ⟨v, hv, hqv⟩ := exists_hasDerivAt_eq_zero (f' := q) hx.2
    (hgc.mono (Icc_subset_Icc hx.1.le le_rfl)) (hgx.trans hgb.symm)
    (fun t ht => hg t ⟨hx.1.trans ht.1, ht.2⟩)
  have hsub : Icc u v ⊆ Ioo a b :=
    fun _ ht => ⟨hu.1.trans_le ht.1, ht.2.trans_lt hv.2⟩
  have hqc : ContinuousOn q (Icc u v) :=
    fun t ht => (hq t (hsub ht)).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_zero
    (f' := fun t => iteratedDeriv 2 f t - 2 * k) (hu.2.trans hv.1) hqc
    (hqu.trans hqv.symm) (fun t ht => hq t (hsub (Ioo_subset_Icc_self ht)))
  refine ⟨ξ, hsub (Ioo_subset_Icc_self hξ), ?_⟩
  change k = 1 / 2 * iteratedDeriv 2 f ξ
  linarith only [he]

abbrev SecondDividedDifferenceAtInteriorPoint := @exercise_7_13_12

theorem exercise_7_13_13 (hf : Differentiable ℝ f) (h0 : f 0 = 0)
    (hb : ∀ x, |deriv f x| ≤ |f x|) : f = 0 := by
  have right {g d : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (d t) t)
      (hg0 : g 0 = 0) (hgd : ∀ t, |d t| ≤ |g t|) (y : ℝ) (hy : 0 ≤ y) : g y = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := g) (f' := d) (K := 1)
      (a := 0) (b := y) (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t _ => (hg t).hasDerivWithinAt) hg0
      (fun t _ => by simpa only [Real.norm_eq_abs, one_mul] using hgd t) y ⟨hy, le_rfl⟩
  funext x
  change f x = 0
  rcases le_total 0 x with hx | hx
  · exact right (d := deriv f) (fun t => (hf t).hasDerivAt) h0 hb x hx
  · have hd (t : ℝ) : HasDerivAt (fun y => f (-y)) (-deriv f (-t)) t := by
      simpa only [Function.comp_def, Pi.neg_apply, mul_neg_one] using
        (hf (-t)).hasDerivAt.comp t (hasDerivAt_id' t).neg
    simpa only [neg_neg] using right (g := fun t => f (-t)) (d := fun t => -deriv f (-t))
      hd (by simpa only [neg_zero] using h0)
      (fun t => by simpa only [abs_neg] using hb (-t)) (-x) (neg_nonneg.mpr hx)

abbrev VanishingUnderSelfDerivativeBound := @exercise_7_13_13

private theorem putnam_linear_eval (J : Set ℝ) (x y : ℝ) :
    taylorWithinEval f 1 J x y = f x + (y - x) * derivWithin f J x := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval]
  norm_num [smul_eq_mul, iteratedDerivWithin_one]

-- The linear and quadratic Taylor terms together tend to zero at every
-- fixed positive step. The third derivative is evaluated strictly inside.
private theorem putnam_step_limit {l h : ℝ} (hh : 0 < h)
    (hf : Differentiable ℝ f) (hd : Differentiable ℝ (deriv f))
    (hdd : Differentiable ℝ (iteratedDeriv 2 f)) (hl : Tendsto f atTop (𝓝 l))
    (h3 : Tendsto (iteratedDeriv 3 f) atTop (𝓝 0)) :
    Tendsto (fun x => h * deriv f x + h ^ 2 / 2 * iteratedDeriv 2 f x) atTop (𝓝 0) := by
  have hc : ContDiff ℝ (2 : ℕ) f := by
    refine (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := 1)).mpr
      ⟨contDiff_one_iff_deriv.mpr ⟨hf, hd.continuous⟩, ?_⟩
    rw [iteratedDeriv_one, contDiff_one_iff_deriv]
    exact ⟨hd, by simpa only [putnam_second_deriv] using hdd.continuous⟩
  have step (x : ℝ) : ∃ z ∈ Ioo x (x + h),
      f (x + h) - (f x + h * deriv f x + h ^ 2 / 2 * iteratedDeriv 2 f x) =
        iteratedDeriv 3 f z * h ^ 3 / 6 := by
    have hxy := lt_add_of_pos_right x hh
    have hu := uniqueDiffOn_uIcc hxy.ne
    have he : EqOn (iteratedDerivWithin 2 f (uIcc x (x + h))) (iteratedDeriv 2 f)
        (uIcc x (x + h)) := fun _ ht => iteratedDerivWithin_eq_iteratedDeriv hu hc.contDiffAt ht
    have hd' : DifferentiableOn ℝ (iteratedDerivWithin 2 f (uIcc x (x + h)))
        (uIoo x (x + h)) :=
      hdd.differentiableOn.congr (fun _ ht => he (uIoo_subset_uIcc_self ht))
    obtain ⟨z, hz, hr⟩ :=
      taylor_mean_remainder_lagrange (n := 2) hxy.ne hc.contDiffOn hd'
    have hz' : z ∈ Ioo x (x + h) := by rwa [uIoo_of_lt hxy] at hz
    have hzJ := uIoo_subset_uIcc_self hz
    have hJ : uIcc x (x + h) ∈ 𝓝 z := by
      rw [uIcc_of_le hxy.le]
      exact Icc_mem_nhds hz'.1 hz'.2
    have he3 : iteratedDerivWithin (2 + 1) f (uIcc x (x + h)) z =
        iteratedDeriv (2 + 1) f z := by
      rw [iteratedDerivWithin_succ, iteratedDeriv_succ, derivWithin_congr he (he hzJ),
        derivWithin_of_mem_nhds hJ]
    have he1 : derivWithin f (uIcc x (x + h)) x = deriv f x :=
      (hf x).hasDerivAt.hasDerivWithinAt.derivWithin (hu x left_mem_uIcc)
    refine ⟨z, hz', ?_⟩
    rw [he3, taylorWithinEval_succ f 1, putnam_linear_eval, he1, he left_mem_uIcc,
      add_sub_cancel_left] at hr
    norm_num [Nat.factorial, smul_eq_mul] at hr
    linarith only [hr]
  choose z hz he using step
  have hzlim : Tendsto z atTop atTop :=
    tendsto_atTop_mono (f := id) (fun x => (hz x).1.le) tendsto_id
  have hshift : Tendsto (fun x : ℝ => x + h) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun x => (lt_add_of_pos_right x hh).le) tendsto_id
  have hr := ((h3.comp hzlim).mul_const (h ^ 3)).div_const 6
  have ht : Tendsto (fun x => f (x + h) - f x - iteratedDeriv 3 f (z x) * h ^ 3 / 6)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, zero_mul, zero_div] using
      ((hl.comp hshift).sub hl).sub hr
  exact ht.congr fun x => by linarith only [he x]

theorem exercise_7_13_14 {l : ℝ} (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (deriv f)) (hdd : Differentiable ℝ (iteratedDeriv 2 f))
    (hl : Tendsto f atTop (𝓝 l)) (h3 : Tendsto (iteratedDeriv 3 f) atTop (𝓝 0)) :
    Tendsto (deriv f) atTop (𝓝 0) ∧ Tendsto (iteratedDeriv 2 f) atTop (𝓝 0) := by
  have h1 := putnam_step_limit (h := 1) (by norm_num) hf hd hdd hl h3
  have h2 := putnam_step_limit (h := 2) (by norm_num) hf hd hdd hl h3
  constructor
  · have ht := ((h1.const_mul 4).sub h2).div_const 2
    rw [mul_zero, sub_zero, zero_div] at ht
    exact ht.congr fun x => by ring
  · have ht := h2.sub (h1.const_mul 2)
    rw [mul_zero, sub_zero] at ht
    exact ht.congr fun x => by ring

abbrev FirstAndSecondDerivativeLimitsFromThird := @exercise_7_13_14

variable {I : Set ℝ}

-- The same Taylor estimate works in either direction, including a
-- one-sided derivative at the base point, and allows a zero step.
private theorem putnam_taylor_bound (hI : OrdConnected I) (hd : DifferentiableOn ℝ f I)
    (hdd : DifferentiableOn ℝ (derivWithin f I) I)
    (h2 : ∀ t ∈ I, |iteratedDerivWithin 2 f I t| ≤ 1) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |f y - (f x + (y - x) * derivWithin f I x)| ≤ (y - x) ^ 2 / 2 := by
  by_cases h : x = y
  · subst y
    simp
  have hJ := hI.uIcc_subset hx hy
  have hu := uniqueDiffOn_uIcc h
  have he : EqOn (derivWithin f (uIcc x y)) (derivWithin f I) (uIcc x y) :=
    fun t ht => ((hd t (hJ ht)).hasDerivWithinAt.mono hJ).derivWithin (hu t ht)
  have hdJ : DifferentiableOn ℝ (derivWithin f (uIcc x y)) (uIcc x y) :=
    (hdd.mono hJ).congr (fun _ ht => he ht)
  have hcJ : ContDiffOn ℝ 1 f (uIcc x y) :=
    (contDiffOn_one_iff_derivWithin hu).mpr ⟨hd.mono hJ, hdJ.continuousOn⟩
  have hd' : DifferentiableOn ℝ (iteratedDerivWithin 1 f (uIcc x y)) (uIoo x y) := by
    rw [iteratedDerivWithin_one]
    exact hdJ.mono uIoo_subset_uIcc_self
  obtain ⟨z, hz, hr⟩ := taylor_mean_remainder_lagrange (n := 1) h hcJ hd'
  have hzJ := uIoo_subset_uIcc_self hz
  have he2 : iteratedDerivWithin (1 + 1) f (uIcc x y) z =
      iteratedDerivWithin (1 + 1) f I z := by
    simp only [iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one]
    rw [derivWithin_congr he (he hzJ)]
    exact derivWithin_subset hJ (hu z hzJ) (hdd z (hJ hzJ))
  have hr' : f y - (f x + (y - x) * derivWithin f I x) =
      iteratedDerivWithin 2 f I z * (y - x) ^ 2 / 2 := by
    rw [he2, putnam_linear_eval, he left_mem_uIcc] at hr
    norm_num [Nat.factorial] at hr
    exact hr
  rw [hr', abs_div, abs_mul, abs_of_nonneg (sq_nonneg (y - x)), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right
    (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (h2 z (hJ hzJ)) (sq_nonneg (y - x))) (by norm_num)

-- For every shorter length, slide a closed segment inside I until it
-- contains x. No endpoint or boundedness assumption on I is needed.
private theorem putnam_span (hI : OrdConnected I) (hl : ENNReal.ofReal 2 ≤ Metric.ediam I)
    {x r : ℝ} (hx : x ∈ I) (hr : 0 < r) (hr2 : r < 2) :
    ∃ u ∈ I, ∃ v ∈ I, u ≤ x ∧ x ≤ v ∧ v - u = r := by
  have longer : ∃ a ∈ I, ∃ b ∈ I, r < b - a := by
    by_contra! h
    have hb : Metric.ediam I ≤ ENNReal.ofReal r := by
      refine Metric.ediam_le_of_forall_dist_le fun a ha b hb => ?_
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith only [h a ha b hb], h b hb a ha⟩
    exact ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr hr2).not_ge
      (hl.trans hb)
  obtain ⟨a, ha, b, hb, hab⟩ := longer
  rcases le_total x a with hxa | hax
  · exact ⟨x, hx, x + r, hI.out hx hb ⟨by linarith, by linarith⟩,
      le_rfl, by linarith, by ring⟩
  rcases le_total x (a + r) with hxar | harx
  · exact ⟨a, ha, a + r, hI.out ha hb ⟨by linarith, by linarith⟩,
      hax, hxar, by ring⟩
  · exact ⟨x - r, hI.out ha hx ⟨by linarith, by linarith⟩, x, hx,
      by linarith, le_rfl, by ring⟩

theorem exercise_7_13_15 (hI : OrdConnected I) (hl : ENNReal.ofReal 2 ≤ Metric.ediam I)
    (hd : DifferentiableOn ℝ f I) (hdd : DifferentiableOn ℝ (derivWithin f I) I)
    (hf : ∀ t ∈ I, |f t| ≤ 1) (h2 : ∀ t ∈ I, |iteratedDerivWithin 2 f I t| ≤ 1) :
    ∀ x ∈ I, |derivWithin f I x| ≤ 2 := by
  intro x hx
  let d := derivWithin f I x
  have shorter (r : ℝ) (hr : 0 < r) (hr2 : r < 2) : |d| * r ≤ 2 + r ^ 2 / 2 := by
    obtain ⟨u, hu, v, hv, hux, hxv, he⟩ := putnam_span hI hl hx hr hr2
    have back := abs_le.mp (putnam_taylor_bound hI hd hdd h2 hx hu)
    have front := abs_le.mp (putnam_taylor_bound hI hd hdd h2 hx hv)
    have hu' := abs_le.mp (hf u hu)
    have hv' := abs_le.mp (hf v hv)
    have cross := mul_nonneg (sub_nonneg.mpr hux) (sub_nonneg.mpr hxv)
    calc
      |d| * r = |d * (v - u)| := by rw [abs_mul, he, abs_of_pos hr]
      _ ≤ 2 + (v - u) ^ 2 / 2 := by
        unfold d
        rw [abs_le]
        constructor <;> linarith only [back.1, back.2, front.1, front.2, hu'.1, hu'.2,
          hv'.1, hv'.2, cross]
      _ = 2 + r ^ 2 / 2 := by rw [he]
  -- Taking the limit from below also covers an open interval of length two.
  have ht : Tendsto (fun r : ℝ => r) (𝓝[<] 2) (𝓝 2) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have bound : |d| * 2 ≤ 2 + (2 : ℝ) ^ 2 / 2 := by
    refine le_of_tendsto_of_tendsto (ht.const_mul |d|) (((ht.pow 2).div_const 2).const_add 2) ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 2)] with r hr
    exact shorter r hr.1 hr.2
  change |d| ≤ 2
  linarith only [bound]

abbrev DerivativeBoundOnIntervalsOfLengthAtLeastTwo := @exercise_7_13_15

end Bruckner.ElementaryRealAnalysis.Chapter07
