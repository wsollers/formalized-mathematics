import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.LHopital
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

variable {s : Set ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem remark_5_16 {u : ℝ → ℂ} {p : ℂ} :
    HasDerivWithinAt u p s x ↔
    HasDerivWithinAt (fun t => (u t).re) p.re s x ∧
    HasDerivWithinAt (fun t => (u t).im) p.im s x := by
  simp only [hasDerivWithinAt_iff_tendsto_slope]
  rw [show slope (fun t => (u t).re) x = fun t => (slope u x t).re by funext t; simp only [slope_def_module,Complex.smul_re,Complex.sub_re],
    show slope (fun t => (u t).im) x = fun t => (slope u x t).im by funext t; simp only [slope_def_module,Complex.smul_im,Complex.sub_im]]
  constructor
  · intro h
    exact ⟨by simpa [Function.comp_def,slope_def_module] using (Complex.continuous_re.tendsto p).comp h,
      by simpa [Function.comp_def,slope_def_module] using (Complex.continuous_im.tendsto p).comp h⟩
  rintro ⟨h,k⟩
  have H : Tendsto (fun t => (slope u x t).re) (𝓝[s \ {x}] x) (𝓝 p.re) := by
    simpa [slope_def_module] using h
  have K : Tendsto (fun t => (slope u x t).im) (𝓝[s \ {x}] x) (𝓝 p.im) := by
    simpa [slope_def_module] using k
  simpa [Function.comp_def] using ((Complex.continuous_ofReal.tendsto _).comp H).add
    (((Complex.continuous_ofReal.tendsto _).comp K).mul_const Complex.I)
noncomputable abbrev ComplexDerivativeByRealAndImaginaryParts := @remark_5_16

theorem remark_5_16_complex {u v : ℝ → ℂ} {p q : ℂ} (h : HasDerivWithinAt u p s x)
    (k : HasDerivWithinAt v q s x) :
    ContinuousWithinAt u s x ∧ HasDerivWithinAt (u+v) (p+q) s x ∧
    HasDerivWithinAt (u*v) (p*v x+u x*q) s x ∧
    (v x ≠ 0 → HasDerivWithinAt (u/v) ((p*v x-u x*q)/v x^2) s x) :=
  ⟨h.continuousWithinAt,h.add k,h.mul k,h.div k⟩
noncomputable abbrev ComplexDerivativeAlgebra := @remark_5_16_complex

theorem remark_5_16_vector {u : ℝ → V} {p : V} :
    HasDerivWithinAt u p s x ↔ Tendsto (fun t => ‖slope u x t - p‖) (𝓝[s \ {x}] x) (𝓝 0) := by
  rw [hasDerivWithinAt_iff_tendsto_slope,tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm]
noncomputable abbrev VectorDerivativeNormLimit := @remark_5_16_vector

theorem remark_5_16_components {n : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n)} : HasDerivWithinAt u p s x ↔
      ∀ i, HasDerivWithinAt (fun t => u t i) (p i) s x := by
  simp only [hasDerivWithinAt_iff_tendsto_slope]
  let e := PiLp.homeomorph 2 (fun _ : Fin n => ℝ)
  constructor
  · intro h i
    exact ((e.continuous.tendsto p).comp h).apply_nhds i
  intro h
  exact (e.symm.continuous.tendsto (e p)).comp (tendsto_pi_nhds.mpr h)
noncomputable abbrev VectorDerivativeByComponents := @remark_5_16_components

theorem remark_5_16_inner {u v : ℝ → V} {p q : V} (h : HasDerivWithinAt u p s x)
    (k : HasDerivWithinAt v q s x) :
    ContinuousWithinAt u s x ∧ HasDerivWithinAt (u+v) (p+q) s x ∧
    HasDerivWithinAt (fun t => inner ℝ (u t) (v t)) (inner ℝ (u x) q + inner ℝ p (v x)) s x :=
  ⟨h.continuousWithinAt,h.add k,h.inner ℝ k⟩
noncomputable abbrev InnerProductDerivativeRule := @remark_5_16_inner

open Complex
noncomputable def example_5_17 (t : ℝ) := Complex.exp (t * I)
noncomputable abbrev UnitCircleExponential := @example_5_17

theorem example_5_17_deriv (t : ℝ) :
    HasDerivAt example_5_17 (I * example_5_17 t) t ∧ ‖I * example_5_17 t‖ = 1 := by
  constructor
  · unfold example_5_17
    simpa [mul_comm] using! (((hasDerivAt_id' t).ofReal_comp.mul_const I).cexp)
  simp [example_5_17, norm_exp_ofReal_mul_I]
noncomputable abbrev UnitSpeedComplexExponential := @example_5_17_deriv

theorem example_5_17_failure : example_5_17 (2*Real.pi) - example_5_17 0 = 0 ∧
    ¬∃ t ∈ Ioo 0 (2*Real.pi), example_5_17 (2*Real.pi) - example_5_17 0 =
      (2*Real.pi : ℝ) • deriv example_5_17 t := by
  have e : example_5_17 (2*Real.pi) - example_5_17 0 = 0 := by
    simp [example_5_17,exp_two_pi_mul_I]
  refine ⟨e,?_⟩
  rintro ⟨t,_,h⟩
  rw [e,(example_5_17_deriv t).1.deriv] at h
  have H := congrArg norm h
  rw [norm_zero,norm_smul,(example_5_17_deriv t).2,mul_one] at H
  exact (norm_ne_zero_iff.mpr Real.two_pi_pos.ne') H.symm
noncomputable abbrev ComplexMeanValueCounterexample := @example_5_17_failure

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
