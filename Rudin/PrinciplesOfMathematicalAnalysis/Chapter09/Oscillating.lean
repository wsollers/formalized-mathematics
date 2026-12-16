import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Real

def exercise_9_16_map (t : ℝ) := t + 2*t^2*sin t⁻¹
noncomputable abbrev OscillatoryPerturbation := @exercise_9_16_map
local notation "F" => exercise_9_16_map

theorem exercise_9_16_origin : HasDerivAt F 1 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have L : Tendsto (fun t : ℝ => 2*t*sin t⁻¹) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm (fun t => show ‖2*t*sin t⁻¹‖ ≤ |2*t| by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)) ?_
    simpa using ((continuous_id.const_mul (2:ℝ)).abs.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  have K := L.const_add 1
  rw [add_zero] at K
  apply K.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  simp [exercise_9_16_map]
  field_simp
  <;> ring
noncomputable abbrev OscillatoryDerivativeAtZero := @exercise_9_16_origin

theorem exercise_9_16_derivative {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt F (1+4*t*sin t⁻¹-2*cos t⁻¹) t := by
  have h := (hasDerivAt_id' t).add ((((hasDerivAt_id' t).pow 2).const_mul 2).mul
    (hasDerivAt_inv ht).sin)
  convert h using 1 <;> try rfl
  all_goals simp <;> field_simp
  <;> ring
noncomputable abbrev OscillatoryDerivative := @exercise_9_16_derivative

theorem exercise_9_16_bound {t : ℝ} (ht : |t| < 1) :
    DifferentiableAt ℝ F t ∧ |deriv F t| ≤ 7 := by
  by_cases h : t = 0
  · subst t
    exact ⟨exercise_9_16_origin.differentiableAt,by norm_num [exercise_9_16_origin.deriv]⟩
  refine ⟨(exercise_9_16_derivative h).differentiableAt, ?_⟩
  rw [(exercise_9_16_derivative h).deriv]
  have b : |t * sin t⁻¹| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ ht.le (abs_nonneg _) (abs_sin_le_one _)
  rw [abs_le] at b ⊢
  constructor <;> linarith [neg_one_le_cos t⁻¹,cos_le_one t⁻¹]
noncomputable abbrev OscillatoryBound := @exercise_9_16_bound

theorem exercise_9_16 (s : Set ℝ) (hs : s ∈ 𝓝 0) : ¬ InjOn F s := by
  obtain ⟨ε,hε,H⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨n,hn⟩ := exists_nat_gt (ε⁻¹ / (2*π))
  have B := (div_lt_iff₀ (by positivity : 0 < 2*π)).mp hn
  let t := ((n:ℝ)*(2*π))⁻¹
  have ht : 0 < t := inv_pos.mpr ((inv_pos.mpr hε).trans B)
  have te : t < ε := by simpa [t,one_div] using one_div_lt_one_div_of_lt (inv_pos.mpr hε) B
  have c : cos t⁻¹ = 1 := by simp [t, cos_nat_mul_two_pi]
  have z : sin t⁻¹ = 0 := sin_eq_zero_iff_cos_eq.mpr (.inl c)
  have e : F t = t := by simp [exercise_9_16_map,z]
  have d : HasDerivAt F (-1) t := by
    have q := exercise_9_16_derivative ht.ne'
    norm_num [z,c] at q
    exact q
  have L := d.tendsto_slope_zero_right.eventually (gt_mem_nhds (by norm_num : (-1:ℝ) < 0))
  have C : Tendsto (fun h => t+h) (𝓝[>] 0) (𝓝 t) := by
    have A : Continuous (fun x : ℝ => t+x) := by fun_prop
    simpa only [add_zero] using (A.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have U := C.eventually (gt_mem_nhds te)
  have P := (d.continuousAt.tendsto.comp C).eventually (lt_mem_nhds (e.symm ▸ ht : 0 < F t))
  obtain ⟨h,h0,l,u,p⟩ := ((show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).and
    (L.and (U.and P))).exists
  change h⁻¹ • (F (t+h)-F t) < (0:ℝ) at l
  rw [smul_eq_mul] at l
  have lt : F (t+h) < F t := sub_neg.mp (neg_of_mul_neg_right l (inv_pos.mpr h0).le)
  have continuousF : Continuous F := Differentiable.continuous (𝕜 := ℝ) (by
    intro x
    by_cases hx : x = 0
    · exact hx.symm ▸ exercise_9_16_origin.differentiableAt
    exact (exercise_9_16_derivative hx).differentiableAt)
  obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc ht.le continuousF.continuousOn
    (show F (t+h) ∈ Icc (F 0) (F t) from ⟨by simpa [exercise_9_16_map] using
      (show 0 < F (t+h) from p).le,lt.le⟩)
  intro inj
  have mem (y : ℝ) (hy : 0 ≤ y) (ye : y < ε) : y ∈ s :=
    H (by simpa [Metric.mem_ball,Real.dist_eq, abs_of_nonneg hy])
  have eq := inj (mem x hx.1 (hx.2.trans_lt te)) (mem (t+h) (by positivity) u) hxe
  linarith [hx.2]
noncomputable abbrev OscillatingInverse := @exercise_9_16

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
