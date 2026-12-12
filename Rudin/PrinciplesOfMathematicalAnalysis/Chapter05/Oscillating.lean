import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.Derivative

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

open Real

noncomputable def example_5_6 (n : ℕ) (t : ℝ) := t^n * sin (1/t)
noncomputable abbrev OscillatingPower := @example_5_6

theorem helper_sine_deriv (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => sin (1/t)) (cos (1/x)*(-(1/x^2))) x := by
  convert! (Real.hasDerivAt_sin (1/x)).comp x ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id' x) hx) using 1
  simp [div_eq_mul_inv]
noncomputable abbrev SineReciprocalDerivative := @helper_sine_deriv

theorem example_5_6_away (hx : x ≠ 0) :
    HasDerivAt (example_5_6 1) (sin (1/x) - 1/x*cos (1/x)) x ∧
    HasDerivAt (example_5_6 2) (2*x*sin (1/x) - cos (1/x)) x := by
  constructor
  · convert! ((hasDerivAt_pow 1 x).mul (helper_sine_deriv hx)) using 1
    norm_num
    field_simp
    ring
  convert! ((hasDerivAt_pow 2 x).mul (helper_sine_deriv hx)) using 1
  norm_num
  field_simp
  ring
noncomputable abbrev BothOscillatingDerivativesAwayFromZero := @example_5_6_away

theorem example_5_6_bound (t : ℝ) : |example_5_6 1 t| ≤ |t| := by
  simpa [example_5_6,abs_mul] using mul_le_mul_of_nonneg_left (abs_sin_le_one (1/t)) (abs_nonneg t)
noncomputable abbrev LinearSineEnvelope := @example_5_6_bound

theorem example_5_6_cont : Continuous (example_5_6 1) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    apply Metric.continuousAt_iff.mpr
    intro ε he
    refine ⟨ε,he,fun y hy => ?_⟩
    have e : example_5_6 1 0 = 0 := by simp [example_5_6]
    rw [e,Real.dist_eq,sub_zero]
    exact (example_5_6_bound y).trans_lt (by simpa [Real.dist_eq] using hy)
  exact (example_5_6_away ht).1.continuousAt
noncomputable abbrev LinearSineContinuous := @example_5_6_cont

theorem example_5_6_failure : ¬DifferentiableAt ℝ (example_5_6 1) 0 := by
  intro h
  have H := hasDerivAt_iff_tendsto_slope.mp h.hasDerivAt
  rw [← nhdsLT_sup_nhdsGT, tendsto_sup] at H
  apply example_4_27d_sides.1
  refine ⟨_,H.2.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ne_of_gt ht
  simp [example_5_6,example_4_27d,slope_def_field,hn]
noncomputable abbrev LinearSineNotDifferentiableAtZero := @example_5_6_failure

theorem converse_failure : ∃ f : ℝ → ℝ, Continuous f ∧ ¬DifferentiableAt ℝ f 0 ∧
    ∀ x ≠ 0, DifferentiableAt ℝ f x :=
  ⟨_,example_5_6_cont,example_5_6_failure,fun _ hx => (example_5_6_away hx).1.differentiableAt⟩
noncomputable abbrev ContinuityDoesNotImplyDifferentiability := @converse_failure

theorem example_5_6_zero : HasDerivAt (example_5_6 2) 0 0 := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have h := (example_5_6_cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  rw [show example_5_6 1 0 = 0 by simp [example_5_6]] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  simp only [slope_def_field, example_5_6]
  norm_num
  field_simp
noncomputable abbrev QuadraticSineDerivativeAtZero := @example_5_6_zero

theorem example_5_6_discontinuous :
    Differentiable ℝ (example_5_6 2) ∧ ¬ContinuousAt (deriv (example_5_6 2)) 0 := by
  constructor
  · intro t
    by_cases ht : t = 0
    · exact ht.symm ▸ example_5_6_zero.differentiableAt
    exact (example_5_6_away ht).2.differentiableAt
  intro h
  obtain ⟨δ,hd,k⟩ := Metric.continuousAt_iff.mp h 1 one_pos
  obtain ⟨t,ht,he⟩ := helper_sine_right hd (show (0 : ℝ) ∈ Icc (-1) 1 by constructor <;> norm_num)
  have H := k (show dist t 0 < δ by simpa [Real.dist_eq,abs_of_pos ht.1] using ht.2)
  change sin (1/t) = 0 at he
  rw [(example_5_6_away ht.1.ne').2.deriv,example_5_6_zero.deriv,Real.dist_eq,he] at H
  have e := Real.sin_sq_add_cos_sq (1/t)
  rw [he] at e
  simp at H e
  rcases e with e|e <;> simp [e] at H
noncomputable abbrev EverywhereDifferentiableWithDiscontinuousDerivative := @example_5_6_discontinuous

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
