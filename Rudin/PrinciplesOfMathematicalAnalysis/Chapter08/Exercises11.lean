import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real MeasureTheory
local notation "μ" => volume.restrict (Ioi (0:ℝ))

theorem helper_laplace_bounded {f : ℝ → ℝ} {B : ℝ} (M : AEStronglyMeasurable f volume)
    (D : ∀ x, |f x| ≤ B) (T : Tendsto f atTop (𝓝 1)) :
    Tendsto (fun t : ℝ => t * ∫ x in Ioi (0:ℝ), exp (-t*x) * f x) (𝓝[>] 0) (𝓝 1) := by
  let F := fun (t x : ℝ) => exp (-x)*f (t⁻¹*x)
  have J : Integrable (fun x : ℝ => exp (-x)) μ := by
    simpa using! integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) 0
  have V : (∫ x : ℝ, exp (-x) ∂μ) = 1 := by
    simpa using integral_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) 0
  have A : Tendsto (fun t => ∫ x, F t x ∂μ) (𝓝[>] 0) (𝓝 (∫ x : ℝ, exp (-x) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => exp (-x)*B) _ _ (J.mul_const B)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simpa [F] using (T.comp (tendsto_inv_nhdsGT_zero.atTop_mul_const hx)).const_mul (exp (-x))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      have Q : Measure.QuasiMeasurePreserving (fun x => t⁻¹*x) volume volume := by
        refine ⟨by fun_prop, ?_⟩
        rw [map_volume_mul_left (inv_ne_zero ht.ne')]
        exact Measure.AbsolutelyContinuous.rfl.smul_left _
      exact J.aestronglyMeasurable.mul (M.comp_quasiMeasurePreserving Q).restrict
    · exact Eventually.of_forall fun t => Eventually.of_forall fun x => by
        unfold F
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
        exact mul_le_mul_of_nonneg_left (D _) (exp_pos _).le
  rw [V] at A
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have K := integral_comp_mul_left_Ioi (fun x => exp (-t*x)*f x) 0 (inv_pos.mpr ht)
  simp only [inv_inv,mul_zero,smul_eq_mul,neg_mul,mul_inv_cancel_left₀ ht.ne'] at K
  simpa only [F,neg_mul] using K
noncomputable abbrev BoundedLaplaceLimit := @helper_laplace_bounded

theorem exercise_8_11 {f : ℝ → ℝ}
    (M : AEStronglyMeasurable f μ)
    (D : ∀ A : ℝ, 0 < A → ∃ B, ∀ x ∈ Ioc (0:ℝ) A, |f x| ≤ B)
    (T : Tendsto f atTop (𝓝 1)) :
    Tendsto (fun t : ℝ => t * ∫ x in Ioi (0:ℝ), exp (-t*x) * f x) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (T.abs.eventually
    (gt_mem_nhds (show |(1:ℝ)| < 2 by norm_num)))
  obtain ⟨B,hB⟩ := D (max a 1) (lt_max_of_lt_right one_pos)
  let g := (Ioi (0:ℝ)).indicator f
  have G : AEStronglyMeasurable g volume := (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr M
  have L : Tendsto g atTop (𝓝 1) := T.congr' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (indicator_of_mem hx f).symm)
  have U (x : ℝ) : |g x| ≤ max B 2 := by
    by_cases h : 0 < x
    · rw [show g x = f x from indicator_of_mem h f]
      by_cases H : x ≤ max a 1
      · exact (hB x ⟨h,H⟩).trans (le_max_left _ _)
      exact (ha x ((le_max_left _ _).trans (le_of_not_ge H))).le.trans (le_max_right _ _)
    · simp [g,h,show 0 ≤ max B 2 by positivity]
  apply (helper_laplace_bounded G U L).congr
  intro t
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [show g x = f x from indicator_of_mem hx f]
noncomputable abbrev LaplaceFinalValue := @exercise_8_11

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
