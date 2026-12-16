import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.PartialStep
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

local notation "B" => ℝ × ℝ

def exercise_9_14_quotient (p : B) := p.1 ^ 3 / (p.1^2+p.2^2)
noncomputable abbrev CubicQuotient := @exercise_9_14_quotient
local notation "Q" => exercise_9_14_quotient

def helper_cubic_velocity (p v : B) : ℝ :=
  (3*p.1^2*v.1*(p.1^2+p.2^2) - p.1^3*(2*p.1*v.1 + 2*p.2*v.2)) /
    (p.1^2+p.2^2)^2
noncomputable abbrev CubicVelocity := @helper_cubic_velocity
local notation "D" => helper_cubic_velocity

theorem helper_radius_positive {p : B} (h : p ≠ 0) : 0 < p.1^2+p.2^2 := by
  by_cases hx : p.1 = 0
  · have hy : p.2 ≠ 0 := fun hy => h (Prod.ext hx hy)
    positivity
  positivity
noncomputable abbrev PositiveSquaredRadius := @helper_radius_positive

theorem exercise_9_14_bound (p : B) : |Q p| ≤ |p.1| := by
  by_cases h : p = 0
  · simp [h, exercise_9_14_quotient]
  rw [exercise_9_14_quotient, abs_div, abs_of_pos (helper_radius_positive h),
    abs_pow, div_le_iff₀ (helper_radius_positive h), pow_succ, sq_abs]
  nlinarith [mul_nonneg (abs_nonneg p.1) (sq_nonneg p.2)]
noncomputable abbrev CubicBound := @exercise_9_14_bound

theorem exercise_9_14_continuous : Continuous Q := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases h : p = 0
  · subst p
    have e : Q 0 = 0 := by simp [exercise_9_14_quotient]
    rw [ContinuousAt,e]
    exact squeeze_zero_norm (fun x => show ‖Q x‖ ≤ |x.1| by simpa using exercise_9_14_bound x)
      (by simpa using continuous_fst.abs.tendsto (0:B))
  have H := (helper_radius_positive h).ne'
  unfold exercise_9_14_quotient
  fun_prop
noncomputable abbrev CubicContinuity := @exercise_9_14_continuous

theorem exercise_9_14_scale (p : B) (c : ℝ) : Q (c • p) = c * Q p := by
  by_cases h : c = 0
  · simp [h, exercise_9_14_quotient]
  by_cases hp : p = 0
  · simp [hp, exercise_9_14_quotient]
  simp only [exercise_9_14_quotient, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_pow, ← mul_add]
  have H := (helper_radius_positive hp).ne'
  field_simp
noncomputable abbrev CubicHomogeneity := @exercise_9_14_scale

theorem exercise_9_14_direction (v : B) : HasLineDerivAt ℝ Q (Q v) 0 v := by
  simpa [HasLineDerivAt,exercise_9_14_scale] using (hasDerivAt_id' (0:ℝ)).mul_const (Q v)
noncomputable abbrev CubicDirectionalDerivative := @exercise_9_14_direction

theorem exercise_9_14_unit {v : B} (hv : v.1^2+v.2^2 = 1) : |Q v| ≤ 1 :=
  (exercise_9_14_bound v).trans (abs_le.mpr ⟨by nlinarith [sq_nonneg v.2],
    by nlinarith [sq_nonneg v.2]⟩)
noncomputable abbrev CubicUnitBound := @exercise_9_14_unit

theorem exercise_9_14_failure : ¬ DifferentiableAt ℝ Q 0 := by
  intro h
  have e : ∀ v, fderiv ℝ Q 0 v = Q v := fun v =>
    (h.hasFDerivAt.hasLineDerivAt v).unique (exercise_9_14_direction v)
  have H := map_add (fderiv ℝ Q 0) ((1,0):B) ((0,1):B)
  simp only [e] at H
  norm_num [exercise_9_14_quotient] at H
noncomputable abbrev NonlinearDirectionalDerivative := @exercise_9_14_failure

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
