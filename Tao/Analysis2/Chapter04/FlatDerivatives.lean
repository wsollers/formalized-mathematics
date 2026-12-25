import Tao.Analysis2.Chapter04.IteratedDerivative
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Exercise 4.5.4 (PDF 95). Differentiating the flat function times
a polynomial in 1/x again gives a function of the same form. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Polynomial Filter Topology

def flatExample (x : ℝ) := if 0 < x then Real.exp (-1/x) else 0

theorem flatExampleBridge : flatExample = expNegInvGlue := by
  funext x
  by_cases h : 0 < x
  · simp [flatExample,expNegInvGlue,h,not_le.mpr h,div_eq_mul_inv]
  · simp [flatExample,expNegInvGlue,h,not_lt.mp h]

lemma flatFactorSlope (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t => p.eval t⁻¹ * expNegInvGlue t)
      ((X^2 * (p - derivative p)).eval x⁻¹ * expNegInvGlue x) x := by
  rcases lt_trichotomy x 0 with negative | rfl | positive
  · rw [expNegInvGlue.zero_of_nonpos negative.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds negative] with y hy
    rw [expNegInvGlue.zero_of_nonpos (le_of_lt hy), mul_zero]
  · -- The difference quotient gains one more factor of 1/x.
    rw [expNegInvGlue.zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    have decay := expNegInvGlue.tendsto_polynomial_inv_mul_zero (p * X)
    apply (decay.mono_left nhdsWithin_le_nhds).congr
    intro y
    simp [slope_def_field, div_eq_mul_inv]
    ring
  · have reciprocal := hasDerivAt_inv positive.ne'
    have polynomial := (p.hasDerivAt x⁻¹).comp x reciprocal
    have exponential := (Real.hasDerivAt_exp (-x⁻¹)).comp x reciprocal.neg
    have product := polynomial.mul exponential
    refine (product.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds positive] with y hy
      simp [Function.comp_def, expNegInvGlue, not_le.mpr hy]
    · simp [expNegInvGlue, positive.not_ge, inv_pow]
      ring

theorem polynomialDerivativeFactor (k : ℕ) :
    ∃ p : ℝ[X], DerivativeOn univ flatExample k =
      fun x => p.eval x⁻¹ * expNegInvGlue x := by
  induction k with
  | zero =>
    refine ⟨1,?_⟩
    rw [derivativeOnZero,flatExampleBridge]
    simp
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨X^2 * (p - derivative p),?_⟩
    funext x
    rw [derivativeOnSucc,hp,derivWithin_univ]
    exact (flatFactorSlope p x).deriv

theorem exercise_4_5_4_flat :
    SmoothOn univ flatExample ∧ ∀ k, DerivativeOn univ flatExample k 0 = 0 := by
  constructor
  · intro k j _ x _
    obtain ⟨p,hp⟩ := polynomialDerivativeFactor j
    rw [hp]
    exact ⟨_,relativeSlopeOnLine (flatFactorSlope p x)⟩
  · intro k
    obtain ⟨p,hp⟩ := polynomialDerivativeFactor k
    simp [hp]

abbrev AllDerivativesZeroAtOrigin := exercise_4_5_4_flat

end

end Tao.Analysis2.Chapter04
