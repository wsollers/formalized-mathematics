import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Gamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.MeanInequalities

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real MeasureTheory

def helper_beta (x y : ℝ) := ∫ t in (0:ℝ)..1, t^(x-1)*(1-t)^(y-1)
noncomputable abbrev BetaValue := @helper_beta

theorem helper_beta_cast (x y t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
    ((t^(x-1)*(1-t)^(y-1) : ℝ) : ℂ) =
    (t:ℂ)^((x:ℂ)-1)*(1-(t:ℂ))^((y:ℂ)-1) := by
  rw [Complex.ofReal_mul,Complex.ofReal_cpow ht.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr ht.2)]
  push_cast
  rfl
noncomputable abbrev BetaIntegrandCast := @helper_beta_cast

theorem theorem_8_20 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (fun t : ℝ => t^(x-1)*(1-t)^(y-1)) volume 0 1 ∧
    BetaValue x y = Gamma x * Gamma y / Gamma (x+y) := by
  have A := Complex.betaIntegral_convergent (u := x) (v := y) hx hy
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at A ⊢
    apply A.re.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [← helper_beta_cast x y t ht]
    rfl
  · apply Complex.ofReal_injective
    unfold BetaValue helper_beta
    rw [← intervalIntegral.integral_ofReal,Complex.ofReal_div,Complex.ofReal_mul,
      ← Complex.Gamma_ofReal,← Complex.Gamma_ofReal,← Complex.Gamma_ofReal,Complex.ofReal_add,
      ← Complex.betaIntegral_eq_Gamma_mul_div _ _ hx hy,Complex.betaIntegral]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with t ht
    exact helper_beta_cast x y t (by simpa [uIoc_of_le zero_le_one] using ht)
noncomputable abbrev BetaIntegral := @theorem_8_20

theorem beta_properties {y : ℝ} (hy : 0 < y) :
    BetaValue 1 y = 1/y ∧
    (∀ x : ℝ, 0 < x → BetaValue (x+1) y = x/(x+y)*BetaValue x y) ∧
    ∀ x : ℝ, 0 < x → Gamma (x+y)/Gamma y * BetaValue x y = Gamma x := by
  have Y := Gamma_pos_of_pos hy
  refine ⟨?_, ?_, ?_⟩
  · rw [(theorem_8_20 one_pos hy).2,Gamma_one,add_comm 1 y,Gamma_add_one hy.ne']
    field_simp
  · intro x hx
    have S := Gamma_pos_of_pos (add_pos hx hy)
    rw [(theorem_8_20 (by positivity : 0 < x+1) hy).2,(theorem_8_20 hx hy).2,
      show x+1+y = x+y+1 by ring,Gamma_add_one hx.ne',Gamma_add_one (add_pos hx hy).ne']
    field_simp
  · intro x hx
    have S := Gamma_pos_of_pos (add_pos hx hy)
    rw [(theorem_8_20 hx hy).2]
    field_simp
noncomputable abbrev BetaProperties := @beta_properties

theorem theorem_8_20_convex {y : ℝ} (hy : 0 < y) :
    ConvexOn ℝ (Ioi 0) (fun x => log (BetaValue x y)) := by
  refine convexOn_iff_forall_pos.mpr ⟨convex_Ioi _, fun x hx z hz a b ha hb hab => ?_⟩
  change 0 < x at hx
  change 0 < z at hz
  simp only [smul_eq_mul]
  let F := fun (u t : ℝ) => t^(u-1)*(1-t)^(y-1)
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have pos (u : ℝ) (hu : 0 < u) : 0 < BetaValue u y := by
    rw [(theorem_8_20 hu hy).2]
    exact div_pos (mul_pos (Gamma_pos_of_pos hu) (Gamma_pos_of_pos hy))
      (Gamma_pos_of_pos (add_pos hu hy))
  have I (u : ℝ) (hu : 0 < u) : Integrable (F u) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (theorem_8_20 hu hy).1
  have V (u : ℝ) : (∫ t, F u t ∂μ) = BetaValue u y :=
    (intervalIntegral.integral_of_le zero_le_one).symm
  have X := pos x hx
  have Z := pos z hz
  have W : 0 < a*x+b*z := by positivity
  rw [← log_rpow X,← log_rpow Z,← log_mul (by positivity) (by positivity)]
  apply log_le_log (pos _ W)
  rw [← div_le_one (by positivity), ← V (a*x+b*z), ← integral_div]
  have U := ((I x hx).div_const (BetaValue x y)).const_mul a
  have T := ((I z hz).div_const (BetaValue z y)).const_mul b
  refine le_trans (integral_mono_ae ((I _ W).div_const _) (U.add T) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨ht,h1⟩ := ht
    have ht' : 0 ≤ 1-t := sub_nonneg.mpr h1
    have P (u : ℝ) : 0 ≤ F u t := by unfold F; positivity
    have G := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le
      (div_nonneg (P x) X.le) (div_nonneg (P z) Z.le) hab
    rw [div_rpow (P x) X.le,div_rpow (P z) Z.le,div_mul_div_comm] at G
    suffices F (a*x+b*z) t = F x t ^ a * F z t ^ b by rw [this]; exact G
    unfold F
    rw [mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) (by positivity),
      mul_mul_mul_comm,← rpow_mul ht.le,← rpow_mul ht.le,← rpow_add ht,
      ← rpow_mul ht',← rpow_mul ht']
    congr 1
    · congr 1; nlinarith
    · by_cases H : t = 1
      · subst t
        simp only [sub_self]
        by_cases E : y = 1
        · simp [E]
        · simp [Real.zero_rpow, sub_ne_zero.mpr E,ha.ne',hb.ne']
      rw [← rpow_add (sub_pos.mpr (lt_of_le_of_ne h1 H)),← mul_add,hab,mul_one]
  · simp only [Pi.add_apply]
    rw [integral_add U T,integral_const_mul,integral_const_mul,integral_div,integral_div,
      V,V,div_self X.ne',div_self Z.ne',mul_one,mul_one,hab]
noncomputable abbrev BetaLogConvexity := @theorem_8_20_convex

theorem theorem_8_21 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 * (∫ t in (0:ℝ)..π/2, sin t ^ (2*x-1) * cos t ^ (2*y-1)) =
      Gamma x * Gamma y / Gamma (x+y) := by
  let f := fun t => sin t ^ 2
  let D := fun t => 2*sin t*cos t
  have A : ∀ t ∈ Ioo 0 (π/2), HasDerivAt f (D t) t := by
    intro t _
    simpa [f,D] using! (hasDerivAt_sin t).pow 2
  have B : ∀ t ∈ Ioo 0 (π/2), 0 < sin t ∧ 0 < cos t := by
    intro t ht
    exact ⟨sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (by linarith [pi_pos])),
      cos_pos_of_mem_Ioo ⟨by linarith [ht.1,pi_pos],ht.2⟩⟩
  have C := integral_Icc_deriv_smul_of_deriv_nonneg (g := fun t : ℝ => t^(x-1)*(1-t)^(y-1))
    (show ContinuousOn f (Icc 0 (π/2)) by unfold f; fun_prop) A
    (fun t ht => by obtain ⟨s,c⟩ := B t ht; unfold D; positivity) pi_div_two_pos.le
  rw [show f 0 = 0 by simp [f],show f (π/2) = 1 by simp [f]] at C
  rw [← (theorem_8_20 hx hy).2,BetaValue,helper_beta,
    intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,← C,
    intervalIntegral.integral_of_le pi_div_two_pos.le,← integral_Icc_eq_integral_Ioc,
    ← integral_const_mul,integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  obtain ⟨s,c⟩ := B t ht
  unfold D f
  rw [smul_eq_mul,← cos_sq',← Real.rpow_two (sin t),← Real.rpow_two (cos t),
    ← rpow_mul s.le,← rpow_mul c.le,show 2*x-1 = 1+2*(x-1) by ring,
    show 2*y-1 = 1+2*(y-1) by ring,rpow_add s,rpow_add c,rpow_one,rpow_one]
  ring
noncomputable abbrev TrigonometricBeta := @theorem_8_21

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
