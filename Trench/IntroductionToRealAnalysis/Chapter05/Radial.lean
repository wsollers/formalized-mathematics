import Trench.IntroductionToRealAnalysis.Chapter05.Poles
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Real Bornology
open scoped Topology

theorem sq2 (x : E 2) : ‖x‖^2 = x 0^2+x 1^2 := by
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]

theorem sq3 (x : E 3) : ‖x‖^2 = x 0^2+x 1^2+x 2^2 := by
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,add_assoc]

theorem escape {n : ℕ} : Tendsto (fun x : E n => ‖x‖^2) (cobounded _) atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_norm_cobounded_atTop

theorem example_5_2_7 : Tendsto (fun x : E 3 => cos ((x 0^2+2*x 1^2+x 2^2)⁻¹))
    (cobounded _) (𝓝 1) := by
  have h : Tendsto (fun x : E 3 => x 0^2+2*x 1^2+x 2^2) (cobounded _) atTop :=
    tendsto_atTop_mono (fun x => by rw [sq3]; nlinarith [sq_nonneg (x 1)]) escape
  simpa [Function.comp_def,Pi.inv_def] using (Real.continuous_cos.tendsto 0).comp h.inv_tendsto_atTop

theorem example_5_2_8 (a : ℝ) (p : 0 < a) (q : a < 1) :
    definition_5_2_5 {x : E 2 | 0 < x 1 ∧ x 1 ≤ a*x 0} (fun x => (x 0-x 1)⁻¹) 0 := by
  constructor
  · rw [isBounded_iff_forall_norm_le]
    rintro ⟨b,h⟩
    let t := |b|+1
    have ht : 0 < t := by unfold t; positivity
    have k := (boundCoord !₂[t,a*t] 0).trans (h _ ⟨mul_pos p ht,le_rfl⟩)
    change |t| ≤ b at k
    rw [abs_of_pos ht] at k; unfold t at k; linarith [le_abs_self b]
  · have t : Tendsto (fun x : E 2 => ‖x‖) (far {x : E 2 | 0 < x 1 ∧ x 1 ≤ a*x 0}) atTop :=
      tendsto_norm_cobounded_atTop.mono_left inf_le_left
    apply Tendsto.inv_tendsto_atTop
    apply tendsto_atTop_mono' _ _ (t.const_mul_atTop (show 0 < (1-a)/2 by linarith))
    filter_upwards [show {x : E 2 | 0 < x 1 ∧ x 1 ≤ a*x 0} ∈
      far {x : E 2 | 0 < x 1 ∧ x 1 ≤ a*x 0} from mem_inf_of_right (by simp)] with x h
    obtain ⟨u,v⟩ := h
    have r : 0 < x 0 := pos_of_mul_pos_right (u.trans_le v) p.le
    have w : x 1 ≤ x 0 := v.trans (mul_le_of_le_one_left r.le q.le)
    have k : ‖x‖ ≤ 2*x 0 := by nlinarith [sq2 x,mul_self_le_mul_self u.le w]
    nlinarith [mul_le_mul_of_nonneg_left k (sub_pos.mpr q).le]

def ell (x : E 3) := x 0^2+2*x 1^2+4*x 2^2
def logRatio (x : E 3) := log (ell x)/‖x‖^2
def wave (x : E 2) := sin (‖x‖^2)/‖x‖
def stripe (x : E 2) := exp (-((x 0+x 1)^2))
def gaussian (x : E 2) := exp (-(‖x‖^2))
def saddleSinc (x : E 2) := sinc (x 0^2-x 1^2)

theorem exercise_5_2_5_a : Tendsto logRatio (cobounded _) (𝓝 0) := by
  have u (x : E 3) : ‖x‖^2 ≤ ell x := by
    rw [sq3]; unfold ell; nlinarith [sq_nonneg (x 1),sq_nonneg (x 2)]
  have v (x : E 3) : ell x ≤ 4*‖x‖^2 := by
    rw [sq3]; unfold ell; nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
  have h : Tendsto (fun x : E 3 => log (4*‖x‖^2)/‖x‖^2) (cobounded _) (𝓝 0) := by
    have k := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (escape (n := 3))).add ((escape (n := 3)).inv_tendsto_atTop.const_mul (log 4))
    simp only [mul_zero,add_zero] at k
    apply k.congr'
    filter_upwards [escape.eventually (eventually_gt_atTop 0)] with x hx
    rw [log_mul (by norm_num) hx.ne']; simp [div_eq_mul_inv,add_mul,add_comm]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [escape.eventually (eventually_ge_atTop 1)] with x hx
    exact div_nonneg (log_nonneg (hx.trans (u x))) (sq_nonneg _)
  · filter_upwards [escape.eventually (eventually_gt_atTop 0)] with x hx
    exact div_le_div_of_nonneg_right (log_le_log (hx.trans_le (u x)) (v x)) hx.le

theorem exercise_5_2_5_b : Tendsto wave (cobounded _) (𝓝 0) := by
  have h : Tendsto (fun x : E 2 => ‖x‖⁻¹) (cobounded _) (𝓝 0) :=
    tendsto_norm_cobounded_atTop.inv_tendsto_atTop
  apply squeeze_zero_norm _ h
  intro x; rw [Real.norm_eq_abs,wave,abs_div,abs_norm]
  simpa [one_div] using div_le_div_of_nonneg_right (abs_sin_le_one (‖x‖^2)) (norm_nonneg x)

private theorem traces (f : E 2 → ℝ) (h : ∀ t : ℝ, f !₂[t,-t] = 1)
    (k : Tendsto (fun t : ℝ => f !₂[t,0]) atTop (𝓝 0)) :
    ¬∃ L, Tendsto f (cobounded _) (𝓝 L) := by
  rintro ⟨l,u⟩
  have a (y : ℝ → ℝ) : Tendsto (fun t : ℝ => f !₂[t,y t]) atTop (𝓝 l) := by
    apply u.comp (f := fun t : ℝ => (!₂[t,y t] : E 2))
    exact tendsto_norm_atTop_iff_cobounded.mp
      (tendsto_atTop_mono (fun t => (le_abs_self t).trans (boundCoord !₂[t,y t] 0)) tendsto_id)
  have r : l = 0 := tendsto_nhds_unique (a fun _ => 0) k
  have s : l = 1 := tendsto_nhds_unique (a Neg.neg)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun t => (h t).symm))
  linarith

theorem exercise_5_2_5_c : ¬∃ L, Tendsto stripe (cobounded _) (𝓝 L) := by
  apply traces _ (by intro t; simp [stripe])
  simpa [stripe,Function.comp_def] using
    tendsto_exp_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0) (α := ℝ)).neg_atTop

theorem exercise_5_2_5_d : Tendsto gaussian (cobounded _) (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (escape (n := 2)))

theorem exercise_5_2_5_e : ¬∃ L, Tendsto saddleSinc (cobounded _) (𝓝 L) := by
  apply traces _ (by intro t; simp [saddleSinc])
  have t : Tendsto (fun t : ℝ => t^2) atTop atTop := tendsto_pow_atTop (by decide)
  apply squeeze_zero_norm' _ t.inv_tendsto_atTop
  filter_upwards [t.eventually (eventually_gt_atTop 0)] with x hx
  simp only [saddleSinc,Real.norm_eq_abs,Matrix.cons_val_zero,Matrix.cons_val_one,
    zero_pow (by decide : 2 ≠ 0),sub_zero,sinc_of_ne_zero hx.ne',abs_div,abs_of_pos hx]
  simpa [one_div] using div_le_div_of_nonneg_right (abs_sin_le_one (x^2)) hx.le

theorem exercise_5_2_10_a : ContinuousOn logRatio {0}ᶜ ∧
    Tendsto logRatio (𝓝[≠] 0) atBot := by
  have p (x : E 3) (h : x ≠ 0) : 0 < ell x := by
    have z := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)
    rw [sq3] at z; unfold ell; nlinarith [sq_nonneg (x 1),sq_nonneg (x 2)]
  constructor
  · intro x hx
    exact (((show Continuous ell by unfold ell; fun_prop).continuousAt.log
      (p x hx).ne').div (continuous_norm.continuousAt.pow 2)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))).continuousWithinAt
  · have h : Tendsto ell (𝓝[≠] 0) (𝓝[>] 0) := posTrace
      (by simpa [ell] using ((show Continuous ell by unfold ell; fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:E 3)}ᶜ))) ((eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ hx => p _ hx)
    have a : Tendsto (fun x : E 3 => ‖x‖^2) (𝓝[≠] 0) (𝓝[>] 0) :=
      posTrace (by simpa [Pi.pow_def] using! ((continuous_norm.pow 2).tendsto (0:E 3)).mono_left (nhdsWithin_le_nhds (s := {(0:E 3)}ᶜ)))
        ((eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ hx => sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
    unfold logRatio
    simpa [Function.comp_def,div_eq_mul_inv] using
      (tendsto_log_nhdsGT_zero.comp h).atBot_mul_atTop₀ (tendsto_inv_nhdsGT_zero.comp a)

theorem exercise_5_2_10_b : Continuous wave := by
  have h : wave = fun x => ‖x‖*sinc (‖x‖^2) := by
    funext x; by_cases a : x = 0
    · simp [a,wave]
    · have b := norm_ne_zero_iff.mpr a
      rw [wave,sinc_of_ne_zero (pow_ne_zero _ b)]; field_simp
  rw [h]; exact continuous_norm.mul (continuous_sinc.comp (continuous_norm.pow 2))

theorem exercise_5_2_10_c : Continuous stripe := by unfold stripe; fun_prop

theorem exercise_5_2_10_d : Continuous gaussian := by unfold gaussian; fun_prop

theorem exercise_5_2_10_e : Continuous saddleSinc ∧ ∀ x : E 2,
    saddleSinc x = if x 0^2 = x 1^2 then 1 else sin (x 0^2-x 1^2)/(x 0^2-x 1^2) := by
  refine ⟨continuous_sinc.comp (by fun_prop),fun x => ?_⟩
  split_ifs with h
  · simp [saddleSinc,h]
  · exact sinc_of_ne_zero (sub_ne_zero.mpr h)

def foil (x : E 2) := (x 0^2+x 1^4)^3/(1+x 0^6*x 1^4)

theorem answer_5_2_8 : Tendsto (fun x : ℝ => foil !₂[x,√x]) atTop (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => (x^2)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).inv_tendsto_atTop
  have h := (t.const_mul 8).div ((t.pow 4).const_add 1) (by norm_num)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  have e : (√x)^4 = x^2 := by rw [show 4 = 2*2 by decide,pow_mul,sq_sqrt hx.le]
  simp [foil,e]; field_simp; ring

theorem exercise_5_2_8 :
    (∀ a : ℝ, Tendsto (fun x : ℝ => foil !₂[x,a*x]) (cobounded ℝ) atTop) ∧
    ¬exercise_5_2_6_a univ foil := by
  constructor
  · intro a
    have t : Tendsto (fun x : ℝ => x^2) (cobounded _) atTop := by
      simpa [Real.norm_eq_abs,Function.comp_def] using
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
          (tendsto_norm_cobounded_atTop (E := ℝ))
    by_cases h : a = 0
    · simpa [foil,h,Function.comp_def] using (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp t
    have z := t.inv_tendsto_atTop
    have b := ((z.const_add (a^4)).pow 3).div ((z.pow 5).const_add (a^4)) (by positivity)
    apply (b.pos_mul_atTop (by positivity) t).congr'
    filter_upwards [t.eventually (eventually_gt_atTop 0)] with x hx
    have e : x ≠ 0 := by intro w; simp [w] at hx
    simp [foil]; field_simp; ring
  · intro h
    obtain ⟨R,b⟩ := h.2 1
    obtain ⟨x,hx,k⟩ := ((eventually_gt_atTop R).and
      (answer_5_2_8.eventually (gt_mem_nhds zero_lt_one))).exists
    exact (b !₂[x,√x] (mem_univ _) (hx.trans_le
      ((le_abs_self x).trans (boundCoord !₂[x,√x] 0)))).not_ge (le_of_lt k)

abbrev AnisotropicCosineAtInfinity := @example_5_2_7 -- 317:65-318:15
abbrev RestrictedWedgeLimit := @example_5_2_8 -- 318:16-319:12
abbrev LogarithmOverSquaredRadius := @exercise_5_2_5_a -- 325:64-65
abbrev BoundedSineOverRadius := @exercise_5_2_5_b -- 325:66-68
abbrev NoUniformGaussianDecayAlongStripes := @exercise_5_2_5_c -- 325:69-69
abbrev RadialGaussianDecay := @exercise_5_2_5_d -- 325:70-70
abbrev DistinctSincTracesAtInfinity := @exercise_5_2_5_e -- 326:3-12
abbrev NonremovableLogarithmicOrigin := @exercise_5_2_10_a -- 326:32-33
abbrev SineOverRadiusAtTheOrigin := @exercise_5_2_10_b -- 326:32-33
abbrev StripeContinuity := @exercise_5_2_10_c -- 326:32-33
abbrev GaussianContinuity := @exercise_5_2_10_d -- 326:32-33
abbrev SincOnBothDiagonals := @exercise_5_2_10_e -- 326:32-33
abbrev VanishingParabolicTrace := @answer_5_2_8 -- 568:30-30
abbrev LinearGrowthDoesNotControlAllTraces := @exercise_5_2_8 -- 326:22-28

end Trench.IntroductionToRealAnalysis.Chapter05
