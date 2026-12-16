import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Complex
open scoped Real

def exercise_9_17_jacobian (f : ℂ → ℂ) (z : ℂ) :=
  let L := fderiv ℝ f z
  (L 1).re * (L I).im - (L I).re * (L 1).im
noncomputable abbrev PlaneJacobian := @exercise_9_17_jacobian

theorem helper_complex_jacobian {f : ℂ → ℂ} {c z : ℂ} (h : HasDerivAt f c z) :
    (∀ v, fderiv ℝ f z v = v*c) ∧ exercise_9_17_jacobian f z = ‖c‖^2 := by
  have e : ∀ v, fderiv ℝ f z v = v*c := by
    intro v
    rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  refine ⟨e, ?_⟩
  simp only [exercise_9_17_jacobian,e,one_mul,mul_re,mul_im,I_re,I_im,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring
noncomputable abbrev RealDifferentialOfHolomorphic := @helper_complex_jacobian

theorem exercise_9_17 (z : ℂ) :
    (exp z).re = Real.exp z.re * Real.cos z.im ∧
    (exp z).im = Real.exp z.re * Real.sin z.im ∧ range exp = {0}ᶜ :=
  ⟨exp_re z, exp_im z, range_exp⟩
noncomputable abbrev PolarMap := @exercise_9_17

theorem exercise_9_17_regular (z : ℂ) : 0 < exercise_9_17_jacobian exp z := by
  rw [(helper_complex_jacobian (hasDerivAt_exp z)).2]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (exp_ne_zero z))
noncomputable abbrev ExponentialJacobian := @exercise_9_17_regular

theorem exercise_9_17_local (z : ℂ) : ∃ U ∈ 𝓝 z, InjOn exp U := by
  let U := {x : ℂ | x - z ∈ expOpenPartialHomeomorph.source}
  have h : (0:ℂ) ∈ expOpenPartialHomeomorph.source :=
    show (0:ℂ).im ∈ Ioo (-π) π by simp [Real.pi_pos]
  have c : Continuous (fun x => x - z) := by fun_prop
  refine ⟨U,(expOpenPartialHomeomorph.open_source.preimage c).mem_nhds
    (by simpa [mem_preimage]), ?_⟩
  intro x hx y hy e
  apply sub_left_inj.mp
    (show x-z = y-z from expOpenPartialHomeomorph.injOn hx hy ?_)
  change exp (x-z) = exp (y-z)
  rw [exp_sub, exp_sub, e]
noncomputable abbrev LocalPolarInjection := @exercise_9_17_local

theorem exercise_9_17_period : ¬ Function.Injective exp := by
  intro h
  have e := h (exp_two_pi_mul_I.trans exp_zero.symm)
  have z : (2:ℂ) * π * I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  exact z e
noncomputable abbrev PolarPeriod := @exercise_9_17_period

theorem exercise_9_17_inverse (z : ℂ) (hz : z.im ∈ Ioo (-π) π) :
    log (exp z) = z ∧ (∀ᶠ y in 𝓝 (exp z), exp (log y) = y) ∧
    ContinuousAt log (exp z) ∧
    (∀ v, fderiv ℝ exp z v = v * exp z) ∧
    (∀ v, fderiv ℝ log (exp z) v = v * (exp z)⁻¹) ∧
    (∀ v, fderiv ℝ log (exp z) (fderiv ℝ exp z v) = v) := by
  have h : exp z ∈ slitPlane := expOpenPartialHomeomorph.map_source hz
  have d := hasDerivAt_log h
  have A := (helper_complex_jacobian (hasDerivAt_exp z)).1
  have B := (helper_complex_jacobian d).1
  refine ⟨log_exp hz.1 hz.2.le, ?_, d.continuousAt,A,B,fun v => ?_⟩
  · filter_upwards [isOpen_slitPlane.mem_nhds h] with y hy using exp_log (slitPlane_ne_zero hy)
  rw [B,A,mul_inv_cancel_right₀ (exp_ne_zero _)]
noncomputable abbrev LogarithmicInverse := @exercise_9_17_inverse

theorem exercise_9_17_point :
    let a : ℂ := ⟨0,π/3⟩
    let b := exp a
    b.re = 1/2 ∧ b.im = Real.sqrt 3/2 ∧ log b = a ∧
    (∀ v, fderiv ℝ exp a v = v*b) ∧
    (∀ v, fderiv ℝ log b v = v*b⁻¹) ∧
    (∀ v, fderiv ℝ log b (fderiv ℝ exp a v) = v) := by
  let a : ℂ := ⟨0,π/3⟩
  have h : a.im ∈ Ioo (-π) π := by
    change π/3 ∈ Ioo (-π) π
    constructor <;> linarith [Real.pi_pos]
  have e := exercise_9_17_inverse a h
  exact ⟨by simp [exp_re,Real.cos_pi_div_three],by simp [exp_im,Real.sin_pi_div_three],
    e.1,e.2.2.2⟩
noncomputable abbrev PolarInverseAtSixtyDegrees := @exercise_9_17_point

theorem exercise_9_17_vertical (x : ℝ) :
    exp '' {z | z.re = x} = {w | ‖w‖ = Real.exp x} := by
  ext w
  constructor
  · rintro ⟨z,h,rfl⟩
    exact (norm_exp z).trans (congrArg Real.exp h)
  intro h
  change ‖w‖ = Real.exp x at h
  have hw : w ≠ 0 := norm_ne_zero_iff.mp (h ▸ (Real.exp_pos x).ne' : ‖w‖ ≠ 0)
  exact ⟨log w,by simp [log_re,h],exp_log hw⟩
noncomputable abbrev ExponentialCircles := @exercise_9_17_vertical

theorem exercise_9_17_horizontal (y : ℝ) :
    exp '' {z | z.im = y} = {w | ∃ r : ℝ, 0 < r ∧ w = r * exp (y*I)} := by
  ext w
  constructor
  · rintro ⟨z,h,rfl⟩
    change z.im = y at h
    refine ⟨Real.exp z.re,Real.exp_pos _,?_⟩
    rw [ofReal_exp,← exp_add,← h,re_add_im]
  rintro ⟨r,h,rfl⟩
  exact ⟨Real.log r + y*I, by simp, by rw [exp_add, ← ofReal_exp,Real.exp_log h]⟩
noncomputable abbrev ExponentialRays := @exercise_9_17_horizontal

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
