import Bruckner.ElementaryRealAnalysis.Chapter05.ContinuityGlobal
import Bruckner.ElementaryRealAnalysis.Chapter07.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Set.Finite.Lemmas

/-! §7.6.1. Both examples need differentiability only in the open interval.
At the endpoints in question even the relative, one-sided derivative fails. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter Real
open scoped Topology

private theorem nearPhase {b : ℝ} (hb : 0 < b) (u : ℝ) :
    ∃ x ∈ Ioo (0 : ℝ) b, sin (1 / x) = sin u := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 / b - u) / (2 * π))
  let t := u + n * (2 * π)
  have ht : 1 / b < t := by
    unfold t
    linarith [(div_lt_iff₀ (show 0 < 2 * π by positivity)).mp hn]
  have hp := (one_div_pos.mpr hb).trans ht
  refine ⟨1 / t, ⟨one_div_pos.mpr hp, (one_div_lt hp hb).mpr ht⟩, ?_⟩
  rw [one_div_one_div]
  exact sin_add_nat_mul_two_pi u n

theorem p450_l22 :
    let f := fun x : ℝ => x * sin (1 / x)
    f 0 = 0 ∧ f (1 / π) = 0 ∧ ContinuousOn f (Icc 0 (1 / π)) ∧
      DifferentiableOn ℝ f (Ioo 0 (1 / π)) ∧
      ¬ DifferentiableWithinAt ℝ f (Icc 0 (1 / π)) 0 ∧
      {c ∈ Ioo 0 (1 / π) | HasDerivAt f 0 c}.Infinite := by
  let f := fun x : ℝ => x * sin (1 / x)
  have hb := one_div_pos.mpr pi_pos
  have hd (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ f x :=
    ((hasDerivAt_id' x).fun_mul
      ((hasDerivAt_const x (1 : ℝ)).fun_div (hasDerivAt_id' x) hx.ne').sin).differentiableAt
  have hc : ContinuousOn f (Icc 0 (1 / π)) := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · subst x
      exact Chapter05.exercise_5_4_25_application.2.continuousWithinAt
    exact (hd x h).continuousAt.continuousWithinAt
  have h₀ : f 0 = 0 := zero_mul _
  refine ⟨h₀, by simp [f, one_div_one_div, sin_pi], hc,
    fun x hx => (hd x hx.1).differentiableWithinAt, ?_, ?_⟩
  · intro h
    let d := derivWithin f (Icc 0 (1 / π)) 0
    have ht : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 d) := by
      have ht' := hasDerivWithinAt_iff_tendsto_slope.mp h.hasDerivWithinAt
      rwa [Icc_sdiff_left, nhdsWithin_Ioc_eq_nhdsGT hb] at ht'
    obtain ⟨b, hb', hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (tendsto_def.mp ht _ (Metric.ball_mem_nhds d (show (0 : ℝ) < 1 / 2 by norm_num)))
    have close (u : ℝ) : |sin u - d| < 1 / 2 := by
      obtain ⟨x, hx, he⟩ := nearPhase hb' u
      have hl : dist (slope f 0 x) d < 1 / 2 := hsub hx
      rw [Real.dist_eq, slope_def_field, h₀, sub_zero, sub_zero] at hl
      change |x * sin (1 / x) / x - d| < 1 / 2 at hl
      rwa [mul_div_cancel_left₀ _ hx.1.ne', he] at hl
    have h₁ := close π
    have h₂ := close (π / 2)
    rw [sin_pi, abs_lt] at h₁
    rw [sin_pi_div_two, abs_lt] at h₂
    linarith [h₁.1, h₂.2]
  · let S := {c ∈ Ioo 0 (1 / π) | HasDerivAt f 0 c}
    have below (b : ℝ) (hp : 0 < b) (hle : b ≤ 1 / π) : ∃ c ∈ S, c < b := by
      obtain ⟨x, hx, he⟩ := nearPhase hp π
      have he' : f 0 = f x := by dsimp only [f]; rw [he, sin_pi]; simp
      obtain ⟨c, hc', hz⟩ := theorem_7_19 hx.1
        (hc.mono (Icc_subset_Icc le_rfl (hx.2.le.trans hle)))
        (fun t ht => (hd t ht.1).differentiableWithinAt) he'
      have hcb := hc'.2.trans hx.2
      exact ⟨c, ⟨⟨hc'.1, hcb.trans_le hle⟩, (hd c hc'.1).hasDerivAt.congr_deriv hz⟩, hcb⟩
    intro hfin
    obtain ⟨x, hx, _⟩ := below (1 / π) hb le_rfl
    obtain ⟨m, hm, hmin⟩ := Set.exists_min_image S id hfin ⟨x, hx⟩
    obtain ⟨y, hy, hy'⟩ := below m hm.1.1 hm.1.2.le
    exact (not_lt_of_ge (hmin y hy)) hy'

abbrev OscillatingRolleExampleWithInfinitelyManyStationaryPoints := p450_l22

private theorem semicircleEndpoint (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) (he : x ^ 2 = 1) :
    ¬ DifferentiableWithinAt ℝ (fun t : ℝ => √(1 - t ^ 2)) (Icc (-1) 1) x := by
  intro h
  have hs : HasDerivWithinAt (fun t : ℝ => (√(1 - t ^ 2)) ^ 2) 0 (Icc (-1) 1) x := by
    simpa [he] using h.hasDerivWithinAt.fun_pow 2
  have hp : HasDerivWithinAt (fun t : ℝ => 1 - t ^ 2) 0 (Icc (-1) 1) x := by
    refine hs.congr_of_mem ?_ hx
    intro t ht
    exact (Real.sq_sqrt (by nlinarith [ht.1, ht.2] : 0 ≤ 1 - t ^ 2)).symm
  have hu := uniqueDiffOn_Icc (show (-1 : ℝ) < 1 by norm_num) x hx
  have heq := (hp.derivWithin hu).symm.trans
    (((example_7_2 x).2.const_sub 1).hasDerivWithinAt.derivWithin hu)
  have : x = 0 := by linarith
  simp [this] at he

theorem exercise_7_6_1 :
    let f := fun x : ℝ => √(1 - x ^ 2)
    ContinuousOn f (Icc (-1) 1) ∧ DifferentiableOn ℝ f (Ioo (-1) 1) ∧
      f (-1) = f 1 ∧ (∃ c ∈ Ioo (-1 : ℝ) 1, c = 0 ∧ HasDerivAt f 0 c) ∧
      ¬ DifferentiableWithinAt ℝ f (Icc (-1) 1) (-1) ∧
      ¬ DifferentiableWithinAt ℝ f (Icc (-1) 1) 1 := by
  let f := fun x : ℝ => √(1 - x ^ 2)
  have hc : ContinuousOn f (Icc (-1) 1) :=
    (continuous_const.sub (continuous_id.pow 2)).sqrt.continuousOn
  have hp (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - x ^ 2 := by
    nlinarith [hx.1, hx.2]
  have hd (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt f (-(2 * x) / (2 * √(1 - x ^ 2))) x :=
    ((example_7_2 x).2.const_sub 1).sqrt (hp x hx).ne'
  have hd' : DifferentiableOn ℝ f (Ioo (-1) 1) :=
    fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  have he : f (-1) = f 1 := by norm_num [f]
  obtain ⟨c, hc', hz⟩ := theorem_7_19 (by norm_num) hc hd' he
  have hq := (hd c hc').deriv.symm.trans hz
  have hn : 2 * √(1 - c ^ 2) ≠ 0 :=
    (mul_pos zero_lt_two (Real.sqrt_pos.2 (hp c hc'))).ne'
  have hz' : c = 0 := by
    have := (div_eq_zero_iff.mp hq).resolve_right hn
    linarith
  exact ⟨hc, hd', he, ⟨c, hc', hz', (hd c hc').congr_deriv hq⟩,
    semicircleEndpoint (-1) (by norm_num) (by norm_num),
    semicircleEndpoint 1 (by norm_num) (by norm_num)⟩

abbrev RollesTheoremOnTheUpperSemicircle := exercise_7_6_1

end Bruckner.ElementaryRealAnalysis.Chapter07
