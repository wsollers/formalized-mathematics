import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_1
open scoped NNReal

theorem exercise_12 :
    ¬ UniformContinuous (fun x : ℝ => x ^ 2) ∧
      UniformContinuous (abs : ℝ → ℝ) ∧
      UniformContinuous (fun x : ℝ => 1 / (1 + x ^ 2)) := by
  refine ⟨?_, Real.uniformContinuous_abs, ?_⟩
  · intro h
    obtain ⟨δ, hδ, hh⟩ := Metric.uniformContinuous_iff.mp h 1 zero_lt_one
    have hd : dist (1 / δ) (1 / δ + δ / 2) < δ := by
      rw [Real.dist_eq]
      have he : 1 / δ - (1 / δ + δ / 2) = -(δ / 2) := by ring
      rw [he, abs_neg, abs_of_pos (half_pos hδ)]
      linarith
    have hlt := hh hd
    rw [Real.dist_eq, abs_sub_comm] at hlt
    have he : (1 / δ + δ / 2) ^ 2 - (1 / δ) ^ 2 = 1 + δ ^ 2 / 4 := by
      field_simp; ring
    rw [he, abs_of_pos (by positivity)] at hlt
    nlinarith [sq_nonneg δ]
  · have hd (x : ℝ) : HasDerivAt (fun y : ℝ => 1 / (1 + y ^ 2))
        (-(2 * x) / (1 + x ^ 2) ^ 2) x := by
      convert! ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).pow 2)).fun_inv
        (show 1 + x ^ 2 ≠ 0 by positivity) using 1 <;> simp [one_div]
    apply (lipschitzWith_of_nnnorm_deriv_le (C := 1) (fun x => (hd x).differentiableAt) ?_).uniformContinuous
    intro x
    change |deriv (fun y : ℝ => 1 / (1 + y ^ 2)) x| ≤ (1 : ℝ)
    rw [(hd x).deriv, abs_div, abs_of_pos (show 0 < (1 + x ^ 2) ^ 2 by positivity)]
    apply (div_le_one (by positivity)).mpr
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1), sq_nonneg (x ^ 2)]
abbrev RealUniformContinuityExamples := exercise_12

theorem exercise_13 {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h : ∃ C : ℝ≥0, ∀ x, ‖deriv f x‖₊ ≤ C) : UniformContinuous f := by
  obtain ⟨C, hC⟩ := h
  exact (lipschitzWith_of_nnnorm_deriv_le hf hC).uniformContinuous
abbrev BoundedDerivativeUniformContinuity := @exercise_13

end Kaplansky.SetTheoryAndMetricSpaces.Section5_1
