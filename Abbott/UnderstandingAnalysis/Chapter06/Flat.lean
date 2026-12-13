import Abbott.UnderstandingAnalysis.Chapter06.Coefficients
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
variable {u v : ℕ → ℝ}

open Polynomial
open scoped ContDiff
noncomputable def flat (x : ℝ) := expNegInvGlue (x^2)
noncomputable def jet (p q : ℝ[X]) (x : ℝ) :=
  p.eval (x^2)⁻¹ * flat x + x * (q.eval (x^2)⁻¹ * flat x)
theorem jetStep (p q : ℝ[X]) : deriv (jet p q) =
    jet (q+2*X*(q-derivative q)) (2*X^2*(p-derivative p)) := by
  funext y
  have h (w : ℝ[X]) := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul w (y^2)).comp y
    ((hasDerivAt_id' y).pow 2)
  erw [show jet p q = _ from (rfl : jet p q = fun x =>
    ((fun z => p.eval z⁻¹ * expNegInvGlue z) ∘ (fun t : ℝ => t^2)) x +
    x * (((fun z => q.eval z⁻¹ * expNegInvGlue z) ∘ (fun t : ℝ => t^2)) x)),
    ((h p).add ((hasDerivAt_id' y).mul (h q))).deriv]
  by_cases e : y = 0
  · simp [e,jet,flat]
  simp [jet,flat]
  field_simp; ring

theorem theorem_P213L005 : ContDiff ℝ ∞ flat ∧
    (∀ y ≠ 0, flat y = Real.exp (-1/y^2)) ∧ deriv flat 0 = 0 := by
  refine ⟨expNegInvGlue.contDiff.comp (contDiff_id.pow 2),fun y hy => ?_,?_⟩
  · simp [flat,expNegInvGlue,(sq_pos_of_ne_zero hy).not_ge,div_eq_mul_inv]
  · rw [show flat = jet 1 0 by ext; simp [jet],jetStep]
    simp [jet]
abbrev SmoothFlat := @theorem_P213L005

theorem exercise_6_6_6_a (x : ℝ) : deriv flat x = 2/x^3*flat x ∧ iteratedDeriv 2 flat 0 = 0 := by
  have h : flat = jet 1 0 := by ext; simp [jet]
  constructor
  · conv_lhs => rw [h,jetStep]
    by_cases e : x = 0
    · simp [e,jet]
    simp [jet]; field_simp
  · rw [h,show 2 = 0+1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero,jetStep,jetStep]
    simp [jet,flat]
abbrev FirstFlatDerivative := @exercise_6_6_6_a

theorem exercise_6_6_6_b (n : ℕ) : (∃ p q, iteratedDeriv n flat = jet p q) ∧
    (∀ x : ℝ, x ≠ 0 → iteratedDeriv 2 flat x = (4/x^6-6/x^4)*flat x ∧
      iteratedDeriv 3 flat x = (8/x^9-36/x^7+24/x^5)*flat x) := by
  constructor
  · induction n with
    | zero => exact ⟨1,0,by ext; simp [jet]⟩
    | succ n ih =>
      obtain ⟨p,q,e⟩ := ih
      rw [iteratedDeriv_succ,e,jetStep]
      exact ⟨_,_,rfl⟩
  intro y hy
  have t : iteratedDeriv 2 flat = jet (2*X^2 + 2*X*(2*X^2-derivative (2*X^2))) 0 := by
    rw [show flat = jet 1 0 by ext; simp [jet],show 2 = 0+1+1 by rfl,
      iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero,jetStep,jetStep]
    simp
  rw [iteratedDeriv_succ (n := 2),t,jetStep]
  constructor <;> simp [jet,derivative_mul,derivative_pow] <;> field_simp <;> ring_nf
  simp
abbrev HigherFlatDerivatives := @exercise_6_6_6_b

theorem exercise_6_6_6_c (n : ℕ) : iteratedDeriv n flat 0 = 0 := by
  obtain ⟨p,q,h⟩ := (exercise_6_6_6_b n).1
  simp [h,jet,flat]
abbrev AllFlatDerivativesVanish := @exercise_6_6_6_c

theorem theorem_P213L053 : UniformSeries (powers (coeff flat)) 0 univ ∧ (∀ x : ℝ, flat x = 0 ↔ x = 0) := by
  have h : powers (coeff flat) = 0 := by ext; simp [powers,coeff,exercise_6_6_6_c]
  constructor
  · rw [h]; apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε; exact Eventually.of_forall fun n x _ => by simpa [partialSum]
  intro y
  simp [flat,sq_nonpos_iff]
abbrev FlatTaylor := @theorem_P213L053

theorem exercise_6_6_7_b : ContDiff ℝ ∞ (Real.sin+flat) ∧ coeff (Real.sin+flat) = coeff Real.sin ∧
    ∀ y ≠ 0, (Real.sin+flat) y ≠ Real.sin y := by
  refine ⟨Real.contDiff_sin.add theorem_P213L005.1,?_,fun y hy => by simp [theorem_P213L053.2,hy]⟩
  funext i
  rw [coeff,iteratedDeriv_add Real.contDiff_sin.contDiffAt
    (theorem_P213L005.1.of_le (mod_cast le_top)).contDiffAt,exercise_6_6_6_c,add_zero,coeff]
abbrev SineImpostor := @exercise_6_6_7_b

theorem exercise_6_6_7_c : ContDiff ℝ ∞ expNegInvGlue ∧ ∀ y : ℝ,
    HasSum (fun n => coeff expNegInvGlue n*y^n) (expNegInvGlue y) ↔ y ≤ 0 := by
  have h (n : ℕ) : ∃ p : ℝ[X], iteratedDeriv n expNegInvGlue =
      fun x => p.eval x⁻¹ * expNegInvGlue x := by
    induction n with
    | zero => exact ⟨1,by ext; simp⟩
    | succ n ih =>
      obtain ⟨p,e⟩ := ih
      rw [iteratedDeriv_succ,e]
      exact ⟨_,funext fun y => (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p y).deriv⟩
  have k (i : ℕ) : coeff expNegInvGlue i = 0 := by
    obtain ⟨p,e⟩ := h i
    simp [coeff,e]
  refine ⟨expNegInvGlue.contDiff,fun y => ?_⟩
  simp only [k,zero_mul]
  exact ⟨fun s => expNegInvGlue.zero_iff_nonpos.mp (s.unique hasSum_zero),
    fun s => by rw [expNegInvGlue.zero_of_nonpos s]; exact hasSum_zero⟩
abbrev HalfLineAgreement := @exercise_6_6_7_c

end Abbott.UnderstandingAnalysis.Chapter06
