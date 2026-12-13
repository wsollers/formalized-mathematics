import Bruckner.ElementaryRealAnalysis.Chapter07.LocalExtrema
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! §7.5, Exercise 2. Both signs occur even on the right of the minimum. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter Real
open scoped Topology
noncomputable section

def p447_l14 (x : ℝ) := x ^ 4 * (2 + sin x⁻¹)
abbrev OscillatingQuartic := p447_l14

private theorem quarticAtZero : HasDerivAt OscillatingQuartic 0 0 := by
  rw [p419_l15, tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hb : Tendsto (fun x : ℝ => |x| ^ 3 * 3) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (ht.abs.pow 3).mul_const 3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn : x ≠ 0 := hx
  have he : (OscillatingQuartic x - OscillatingQuartic 0) / (x - 0) =
      x ^ 3 * (2 + sin x⁻¹) := by
    simp only [OscillatingQuartic, p447_l14, zero_pow (by decide : (4 : ℕ) ≠ 0),
      zero_mul, sub_zero]
    field_simp <;> ring
  rw [Real.norm_eq_abs, he, abs_mul, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact abs_le.mpr ⟨by linarith [neg_one_le_sin x⁻¹], by linarith [sin_le_one x⁻¹]⟩

private theorem quarticAway {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt OscillatingQuartic (x ^ 2 * (4 * x * (2 + sin x⁻¹) - cos x⁻¹)) x := by
  have hd := ((hasDerivAt_id' x).fun_pow 4).fun_mul ((hasDerivAt_inv hx).sin.const_add 2)
  have he : (↑(4 : ℕ) * x ^ (4 - 1 : ℕ) * 1) * (2 + sin x⁻¹) +
      x ^ 4 * (cos x⁻¹ * (-(x ^ 2)⁻¹)) =
      x ^ 2 * (4 * x * (2 + sin x⁻¹) - cos x⁻¹) := by
    norm_num
    field_simp
    <;> ring
  rw [← he]
  exact hd

theorem exercise_7_5_2_a :
    Differentiable ℝ OscillatingQuartic ∧ HasDerivAt OscillatingQuartic 0 0 := by
  refine ⟨fun x => ?_, quarticAtZero⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact quarticAtZero.differentiableAt
  · exact (quarticAway hx).differentiableAt

abbrev OscillatingQuarticDifferentiableEverywhere := exercise_7_5_2_a

theorem exercise_7_5_2_b :
    OscillatingQuartic 0 = 0 ∧ IsMinOn OscillatingQuartic univ 0 := by
  have h : OscillatingQuartic 0 = 0 := by simp [OscillatingQuartic, p447_l14]
  refine ⟨h, isMinOn_iff.mpr fun x _ => ?_⟩
  rw [h]
  exact mul_nonneg (by positivity : 0 ≤ x ^ 4)
    (show 0 ≤ 2 + sin x⁻¹ by linarith [neg_one_le_sin x⁻¹])

abbrev OscillatingQuarticAbsoluteMinimum := exercise_7_5_2_b

theorem exercise_7_5_2_c (U : Set ℝ) (hU : U ∈ 𝓝 (0 : ℝ)) :
    (∃ x ∈ U, 0 < x ∧ 0 < deriv OscillatingQuartic x) ∧
    (∃ y ∈ U, 0 < y ∧ deriv OscillatingQuartic y < 0) := by
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / δ) 12 / (2 * π))
  let t := (n : ℝ) * (2 * π)
  have ht : max (1 / δ) 12 < t := (div_lt_iff₀ (by positivity : 0 < 2 * π)).mp hn
  have near (s : ℝ) (h : t ≤ s) : s⁻¹ ∈ U ∧ 0 < s⁻¹ ∧ s⁻¹ < 1 / 12 := by
    have h₁ := ((le_max_left _ _).trans_lt ht).trans_le h
    have h₂ := ((le_max_right _ _).trans_lt ht).trans_le h
    have hp : 0 < s := by linarith
    refine ⟨hs ?_, inv_pos.mpr hp, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hp), ← one_div,
        div_lt_iff₀ hp, mul_comm]
      exact (div_lt_iff₀ hδ).mp h₁
    · rw [← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) h₂
  constructor
  · obtain ⟨hu, hp, _⟩ := near (t + π) (le_add_of_nonneg_right pi_pos.le)
    refine ⟨_, hu, hp, ?_⟩
    rw [(quarticAway hp.ne').deriv, inv_inv, show cos (t + π) = -1 from cos_nat_mul_two_pi_add_pi n]
    have hq : 0 < 2 + sin (t + π) := by linarith [neg_one_le_sin (t + π)]
    exact mul_pos (pow_pos hp 2) (by linarith [mul_pos (show 0 < 4 * (t + π)⁻¹ by linarith) hq])
  · obtain ⟨hu, hp, hb⟩ := near t le_rfl
    refine ⟨_, hu, hp, ?_⟩
    rw [(quarticAway hp.ne').deriv, inv_inv, show cos t = 1 from cos_nat_mul_two_pi n]
    apply mul_neg_of_pos_of_neg (pow_pos hp 2)
    have h := mul_le_mul_of_nonneg_left (sin_le_one t) hp.le
    nlinarith

abbrev BothDerivativeSignsNearTheMinimum := exercise_7_5_2_c

end
end Bruckner.ElementaryRealAnalysis.Chapter07
