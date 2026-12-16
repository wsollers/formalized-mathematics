import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Correction
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Rescaling

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real MeasureTheory

theorem theorem_8_22_kernel {x s : ℝ} (hx : 0 < x) (hs : -1 < √(2/x)*s) :
    StirlingDomination x s = exp (-(s^2)*StirlingAuxiliary (√(2/x)*s)) := by
  unfold StirlingDomination stirling_dominance
  rw [if_pos hs]
  let u := √(2/x)*s
  have P : 0 < 1+u := by unfold u; linarith
  by_cases H : s = 0
  · subst s; simp [StirlingBase,helper_base]
  have N : u ≠ 0 := mul_ne_zero (by positivity) H
  have A : u^2 = 2/x*s^2 := by unfold u; rw [mul_pow,Real.sq_sqrt (by positivity)]
  change ((1+u)*exp (-u))^x = exp (-(s^2)*StirlingAuxiliary u)
  rw [theorem_8_22_formula hs N, rpow_def_of_pos (by positivity),
    log_mul P.ne' (exp_pos _).ne',log_exp,A]
  congr 1
  field_simp
  unfold u
  ring
noncomputable abbrev StirlingKernelFormula := @theorem_8_22_kernel

theorem helper_joint {ι : Type*} {l : Filter ι} {x t : ι → ℝ} {s : ℝ}
    (X : Tendsto x l atTop) (T : Tendsto t l (𝓝 s)) :
    Tendsto (fun i => StirlingDomination (x i) (t i)) l (𝓝 (exp (-(s^2)))) := by
  have U := ((tendsto_const_nhds.div_atTop X (a := (2:ℝ))).sqrt).mul T
  rw [Real.sqrt_zero,zero_mul] at U
  have C := theorem_8_22_continuous.continuousAt (Ioi_mem_nhds (by norm_num : (-1:ℝ) < 0))
  have V := (((T.pow 2).neg).mul (C.tendsto.comp U)).rexp
  rw [theorem_8_22_zero,mul_one] at V
  apply V.congr'
  filter_upwards [X.eventually (eventually_gt_atTop 0), U.eventually
    (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))] with i hi h
  exact (theorem_8_22_kernel hi h).symm
noncomputable abbrev StirlingJointLimit := @helper_joint

theorem theorem_8_22_uniform (A : ℝ) :
    TendstoUniformlyOn StirlingDomination (fun s => exp (-(s^2))) atTop (Icc (-A) A) := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro s _
  have T : Tendsto (@Prod.snd ℝ ℝ) (atTop ×ˢ 𝓝[Icc (-A) A] s) (𝓝 s) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  exact ((((T.pow 2).neg).rexp).prodMk_nhds (helper_joint tendsto_fst T)).mono_right
    (nhds_le_uniformity _)
noncomputable abbrev StirlingUniformGaussianLimit := @theorem_8_22_uniform

theorem theorem_8_22_negative {x s : ℝ} (hx : 0 < x) (hs : s < 0) :
    0 ≤ StirlingDomination x s ∧ StirlingDomination x s < exp (-(s^2)) := by
  by_cases H : -1 < √(2/x)*s
  · rw [theorem_8_22_kernel hx H]
    refine ⟨(exp_pos _).le,exp_lt_exp.mpr ?_⟩
    have A := theorem_8_22_strict (show √(2/x)*s ∈ Ioi (-1) from H)
      (show (0:ℝ) ∈ Ioi (-1) by norm_num) (mul_neg_of_pos_of_neg (by positivity) hs)
    rw [theorem_8_22_zero] at A
    nlinarith [mul_pos (sq_pos_of_ne_zero hs.ne) (sub_pos.mpr A)]
  · unfold StirlingDomination stirling_dominance
    rw [if_neg H]
    exact ⟨le_rfl,exp_pos _⟩
noncomputable abbrev StirlingNegativeBound := @theorem_8_22_negative

theorem theorem_8_22_positive {x s : ℝ} (hx : 1 < x) (hs : 0 < s) :
    0 < StirlingDomination x s ∧ StirlingDomination x s < StirlingDomination 1 s := by
  have X := zero_lt_one.trans hx
  have P : -1 < √(2/x)*s := by exact neg_one_lt_zero.trans (by positivity)
  have Q : -1 < √(2/1)*s := by exact neg_one_lt_zero.trans (by positivity)
  rw [theorem_8_22_kernel X P,theorem_8_22_kernel one_pos Q]
  refine ⟨exp_pos _,exp_lt_exp.mpr ?_⟩
  apply mul_lt_mul_of_neg_left _ (by exact neg_neg_of_pos (by positivity))
  exact theorem_8_22_strict P Q (mul_lt_mul_of_pos_right
    (Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_left two_pos one_pos hx)) hs)
noncomputable abbrev StirlingPositiveBound := @theorem_8_22_positive

theorem theorem_8_22_limit :
    Tendsto (fun x => ∫ s : ℝ, StirlingDomination x s) atTop (𝓝 (√π)) := by
  have G : Integrable (fun t : ℝ => exp (-(t^2))) := by
    simpa using integrable_exp_neg_mul_sq one_pos
  rw [← gaussian]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun s => exp (-(s^2)) + ‖StirlingDomination 1 s‖) _
    _ (G.add (theorem_8_22_integrable one_pos).norm)
  · exact Eventually.of_forall fun s => helper_joint tendsto_id tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (theorem_8_22_integrable hx).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    apply Eventually.of_forall
    intro s
    rw [Real.norm_eq_abs]
    rcases lt_trichotomy s 0 with h|h|h
    · obtain ⟨p,q⟩ := theorem_8_22_negative (zero_lt_one.trans hx) h
      rw [abs_of_nonneg p]
      exact q.le.trans (le_add_of_nonneg_right (norm_nonneg _))
    · subst s
      simp [StirlingDomination,stirling_dominance,StirlingBase,helper_base]
    · obtain ⟨p,q⟩ := theorem_8_22_positive hx h
      rw [abs_of_pos p,Real.norm_eq_abs]
      exact (q.le.trans (le_abs_self _)).trans (le_add_of_nonneg_left (exp_pos _).le)
noncomputable abbrev StirlingIntegralLimit := @theorem_8_22_limit

theorem theorem_8_22 :
    Tendsto (fun x : ℝ => Gamma (x+1) / ((x/exp 1)^x * √(2*π*x))) atTop (𝓝 1) := by
  have T := theorem_8_22_limit.div_const (√π)
  rw [div_self (by positivity : √π ≠ 0)] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [theorem_8_22_rescale hx,div_rpow hx.le (exp_pos _).le,← exp_mul,one_mul,
    exp_neg,show 2*π*x = 2*x*π by ring,Real.sqrt_mul (by positivity : 0 ≤ 2*x)]
  field_simp
noncomputable abbrev RealStirling := @theorem_8_22

theorem theorem_8_22_factorial :
    Tendsto (fun n : ℕ => (n.factorial:ℝ) / (((n:ℝ)/exp 1)^n * √(2*π*n))) atTop (𝓝 1) := by
  simpa only [Function.comp_def,Gamma_nat_eq_factorial,
    Real.rpow_natCast] using theorem_8_22.comp tendsto_natCast_atTop_atTop
noncomputable abbrev FactorialStirling := @theorem_8_22_factorial

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
