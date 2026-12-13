import Bruckner.ElementaryRealAnalysis.Chapter09.UniformIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! §9.5. The geometric series begins at degree zero. In Example 9.31
index zero denotes the first positive integer. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter Chapter08
open scoped Topology

theorem p591_l06 :
    PointwiseSeriesOn (fun k t => t ^ k) (fun t => 1 / (1 - t)) (Ioo (-1) 1) := by
  intro t ht
  dsimp only
  rw [one_div]
  exact (hasSum_geometric_of_abs_lt_one (abs_lt.mpr ht)).tendsto_sum_nat

abbrev PointwiseGeometricSeriesOnOpenUnitInterval := p591_l06

theorem p591_l14 {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (∫ t in (0 : ℝ)..x, 1 / (1 - t)) = -Real.log (1 - x) ∧
    Chapter03.OrderedSum (fun k => x ^ (k + 1) / ((k : ℝ) + 1)) (-Real.log (1 - x)) := by
  constructor
  · rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => 1 / t) 1,
      sub_zero, integral_one_div_of_pos (sub_pos.mpr hx.2) zero_lt_one, one_div, Real.log_inv]
  · exact (Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr hx)).tendsto_sum_nat

abbrev LogarithmAsIntegralAndOrderedPowerSeries := @p591_l14

theorem example_9_28 {x : ℝ} (hx : 0 < x) (hx₁ : x < 1) :
    UniformSeriesOn (fun k t => t ^ k) (fun t => 1 / (1 - t)) (Icc 0 x) ∧
      HasRiemannIntegral (fun t => 1 / (1 - t)) 0 x (-Real.log (1 - x)) ∧
      Chapter03.OrderedSum (fun k => x ^ (k + 1) / ((k : ℝ) + 1))
        (∫ t in (0 : ℝ)..x, 1 / (1 - t)) := by
  have hu : UniformSeriesOn (fun k t => t ^ k) (fun t => 1 / (1 - t)) (Icc 0 x) := by
    have hm := tendstoUniformlyOn_tsum_nat (f := fun (k : ℕ) (t : ℝ) => t ^ k)
      (s := Icc 0 x) (summable_geometric_of_lt_one hx.le hx₁) (by
        intro k t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1 k)]
        exact pow_le_pow_left₀ ht.1 ht.2 k)
    apply hm.congr_right
    intro t ht
    dsimp only
    rw [tsum_geometric_of_lt_one ht.1 (ht.2.trans_lt hx₁), one_div]
  have hc (k : ℕ) : ContinuousOn (fun t : ℝ => t ^ k) (Icc 0 x) :=
    continuousOn_id.pow k
  obtain ⟨hf, hs⟩ := corollary_9_27 hx hc hu
  refine ⟨hu, (riemannIntegral_iff (p533_l42 hx hf)).mpr
    (p591_l14 (x := x) ⟨by linarith, hx₁⟩).1.symm, ?_⟩
  have he (k : ℕ) : (∫ t in (0 : ℝ)..x, t ^ k) = x ^ (k + 1) / ((k : ℝ) + 1) := by
    rw [integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
  simpa only [he] using hs

abbrev IntegratingTheUniformGeometricSeries := @example_9_28

theorem example_9_31 :
    (∀ (n : ℕ) (x : ℝ), x ∈ Icc (1 : ℝ) 2 →
      0 < Real.exp (-((n : ℝ) + 1) * x ^ 2) ∧
      Real.exp (-((n : ℝ) + 1) * x ^ 2) ≤ Real.exp (-((n : ℝ) + 1))) ∧
    Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) ∧
    UniformLimitOn (fun n x => Real.exp (-((n : ℝ) + 1) * x ^ 2)) (fun _ => 0) (Icc 1 2) ∧
    Tendsto (fun n : ℕ => ∫ x in (1 : ℝ)..2, Real.exp (-((n : ℝ) + 1) * x ^ 2))
      atTop (𝓝 0) := by
  have hb (n : ℕ) (x : ℝ) (hx : x ∈ Icc (1 : ℝ) 2) :
      Real.exp (-((n : ℝ) + 1) * x ^ 2) ≤ Real.exp (-((n : ℝ) + 1)) := by
    apply Real.exp_le_exp.mpr
    have hs : 1 ≤ x ^ 2 := by nlinarith [hx.1]
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity) (sub_nonneg.mpr hs)]
  have he : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat (f := fun n : ℕ => Real.exp (-(n : ℝ))) 1).mpr h
  have hu : UniformLimitOn (fun n x => Real.exp (-((n : ℝ) + 1) * x ^ 2))
      (fun _ => 0) (Icc 1 2) := by
    apply (definition_9_9_iff _ _ _).mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds hε))
    refine ⟨N, fun n hn x hx => ?_⟩
    rw [sub_zero, abs_of_pos (Real.exp_pos _)]
    exact (hb n x hx).trans_lt (hN n hn)
  refine ⟨fun n x hx => ⟨Real.exp_pos _, hb n x hx⟩, he, hu, ?_⟩
  have hc (n : ℕ) : ContinuousOn (fun x : ℝ => Real.exp (-((n : ℝ) + 1) * x ^ 2))
      (Icc 1 2) := (continuous_const.mul (continuous_id.pow 2)).rexp.continuousOn
  simpa using (theorem_9_26 (by norm_num) hc hu).2

abbrev GaussianSequenceUniformAndIntegralLimitsAwayFromZero := example_9_31

end Bruckner.ElementaryRealAnalysis.Chapter09
