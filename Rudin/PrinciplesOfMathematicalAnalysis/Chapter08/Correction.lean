import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Gaussian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real MeasureTheory

def stirling_aux (u : ℝ) := ∫ t in (0:ℝ)..1, 2*t/(1+u*t)
noncomputable abbrev StirlingAuxiliary := @stirling_aux

theorem helper_den {u t : ℝ} (hu : -1 < u) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < 1+u*t := by
  by_cases H : 0 ≤ u
  · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg H ht.1)
  nlinarith [mul_le_mul_of_nonpos_left ht.2 (le_of_not_ge H)]
noncomputable abbrev CorrectionDenominator := @helper_den

theorem helper_cont {u : ℝ} (hu : -1 < u) :
    ContinuousOn (fun t : ℝ => 2*t/(1+u*t)) (Icc 0 1) := by
  exact (by fun_prop : ContinuousOn (fun t : ℝ => 2*t) (Icc 0 1)).div
    (by fun_prop) (fun _ ht => (helper_den hu ht).ne')
noncomputable abbrev CorrectionIntegrandContinuous := @helper_cont

theorem theorem_8_22_strict : StrictAntiOn StirlingAuxiliary (Ioi (-1)) := by
  intro u hu v hv h
  have A (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : 2*t/(1+v*t) < 2*t/(1+u*t) := by
    have p := ht.1
    exact div_lt_div_of_pos_left (by positivity) (helper_den hu (Ioc_subset_Icc_self ht))
      (by gcongr)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one (helper_cont hv) (helper_cont hu) (fun t ht => (A t ht).le)
    ⟨1,right_mem_Icc.mpr zero_le_one,A 1 ⟨one_pos,le_rfl⟩⟩
noncomputable abbrev StirlingCorrectionDecreases := @theorem_8_22_strict

theorem theorem_8_22_zero : StirlingAuxiliary 0 = 1 := by
  unfold StirlingAuxiliary stirling_aux
  simp only [zero_mul,add_zero,div_one]
  rw [intervalIntegral.integral_const_mul,integral_id]
  norm_num
noncomputable abbrev StirlingCorrectionAtZero := @theorem_8_22_zero

theorem theorem_8_22_formula {u : ℝ} (hu : -1 < u) (h : u ≠ 0) :
    StirlingAuxiliary u = 2/u^2 * (u-log (1+u)) := by
  let F := fun t => 2/u^2 * (u*t-log (1+u*t))
  have A : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt F (2*t/(1+u*t)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have p := helper_den hu ht
    have T := (hasDerivAt_id' t).const_mul u
    convert! ((T.sub ((T.const_add 1).log p.ne')).const_mul (2/u^2)) using 1
    change 2*t/(1+u*t) = 2/u^2 * (u*1 - u*1/(1+u*t))
    field_simp
    ring_nf
    all_goals field_simp [show 1+t*u ≠ 0 by rw [mul_comm t u]; exact p.ne']; ring
  have I := (helper_cont hu).intervalIntegrable_of_Icc zero_le_one (μ := volume)
  unfold StirlingAuxiliary stirling_aux
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt A I]
  simp [F]
noncomputable abbrev StirlingCorrectionFormula := @theorem_8_22_formula

theorem theorem_8_22_continuous : ContinuousOn StirlingAuxiliary (Ioi (-1)) := by
  let f := fun (u : Ioi (-1:ℝ)) (t : ℝ) => 2*t/(1+u.val*(max 0 (min t 1)))
  have C : Continuous (Function.uncurry f) := by
    apply Continuous.div (by fun_prop)
      (by fun_prop)
    intro p
    exact (helper_den p.1.property ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩).ne'
  rw [continuousOn_iff_continuous_restrict]
  apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) C 0 1).congr
  intro u
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  simp [f,min_eq_left ht.2,max_eq_right ht.1]
noncomputable abbrev StirlingCorrectionContinuous := @theorem_8_22_continuous

theorem theorem_8_22_infty : Tendsto StirlingAuxiliary atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0:ℝ))) (tendsto_const_nhds.div_atTop tendsto_id (a := (2:ℝ)))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    rw [theorem_8_22_formula (by linarith : -1 < u) hu.ne']
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by linarith [log_le_sub_one_of_pos (show 0 < 1+u by positivity)]))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    rw [theorem_8_22_formula (by linarith : -1 < u) hu.ne']
    change 2/u^2 * (u-log (1+u)) ≤ 2/u
    field_simp
    linarith [log_nonneg (show 1 ≤ 1+u by linarith)]
noncomputable abbrev StirlingCorrectionRightLimit := @theorem_8_22_infty

theorem theorem_8_22_left : Tendsto StirlingAuxiliary (𝓝[>] (-1)) atTop := by
  have L : Tendsto (fun u : ℝ => u) (𝓝[>] (-1)) (𝓝 (-1)) := nhdsWithin_le_nhds
  have U : Tendsto (fun u : ℝ => 1+u) (𝓝[>] (-1)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_const_nhds (x := (1:ℝ))).add L
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [mem_Ioi] at *
      linarith
  have V : Tendsto (fun u : ℝ => 2/u^2) (𝓝[>] (-1)) (𝓝 2) := by
    have A : ContinuousAt (fun u : ℝ => 2/u^2) (-1) := by fun_prop (disch := norm_num)
    simpa using A.continuousWithinAt (s := Ioi (-1)) |>.tendsto
  have T := V.pos_mul_atTop (by norm_num)
    (L.add_atTop (tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp U)))
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin, L.eventually (gt_mem_nhds (by norm_num : (-1:ℝ) < 0))]
    with u hu h
  simpa only [Function.comp_apply,sub_eq_add_neg] using (theorem_8_22_formula hu h.ne).symm
noncomputable abbrev StirlingCorrectionLeftLimit := @theorem_8_22_left

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
