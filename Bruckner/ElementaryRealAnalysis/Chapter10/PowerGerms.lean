import Bruckner.ElementaryRealAnalysis.Chapter10.Centered
import Mathlib.Analysis.Analytic.Basic

/-! Near the center, a scalar analytic expansion and an ordered
representation agree. This does not identify their boundary behavior. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set FormalMultilinearSeries
open scoped Topology

variable {a : ℕ → ℝ} {x₀ : ℝ} {f g : ℝ → ℝ} {U : Set ℝ}

theorem substitutionSums (h : HasFPowerSeriesAt f (ofScalars ℝ a) x₀) :
    ∀ᶠ x in 𝓝 x₀, HasSum (fun k => a k * (x - x₀) ^ k) (f x) := by
  simpa only [coeff_ofScalars, smul_eq_mul, mul_comm] using hasFPowerSeriesAt_iff'.mp h

theorem substitutionInterval (h : HasFPowerSeriesAt f (ofScalars ℝ a) x₀) :
    ∃ r > 0, RepresentsOn a x₀ f (Metric.ball x₀ r) := by
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff_ball.mp (substitutionSums h)
  exact ⟨r, hr, fun x hx => (hs x hx).tendsto_sum_nat⟩

theorem substitutionInput (hU : U ∈ 𝓝 x₀) (hg : RepresentsOn a x₀ g U) :
    HasFPowerSeriesAt g (ofScalars ℝ a) x₀ := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  have hd : |x₀ + s - x₀| = s := by rw [add_sub_cancel_left, abs_of_pos hs]
  have hy : x₀ + s ∈ U := hsub (by rwa [Metric.mem_ball, Real.dist_eq, hd])
  have hc : Chapter03.PowerConverges a (x₀ + s - x₀) := ⟨_, hg _ hy⟩
  rw [hasFPowerSeriesAt_iff']
  filter_upwards [hU, Metric.ball_mem_nhds x₀ hs] with x hx hxs
  have hlt : |x - x₀| < |x₀ + s - x₀| := by
    rw [hd]
    rwa [Metric.mem_ball, Real.dist_eq] at hxs
  have hsum := (Summable.of_abs (Chapter03.exercise_3_6_25_b hc hlt)).hasSum
  have heq := Chapter03.theorem_3_7 hsum.tendsto_sum_nat (hg x hx)
  rw [heq] at hsum
  simpa only [Chapter03.PowerSeriesTerms, Chapter03.p193_l22, coeff_ofScalars,
    smul_eq_mul, mul_comm] using hsum

end Bruckner.ElementaryRealAnalysis.Chapter10
