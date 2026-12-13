import Bruckner.ElementaryRealAnalysis.Chapter12.ParameterMoving
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! §12.3, Examples 12.10 and 12.12 and Exercises 1–2. Both the
Leibniz and direct elementary calculations for (19) are included. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter08 Real Set

theorem example_12_10 (a b y : ℝ) :
    OrientedRiemannIntegral (fun x => sin (x * y)) a b (∫ x in a..b, sin (x * y)) ∧
    OrientedRiemannIntegral (fun x => x * cos (x * y)) a b (∫ x in a..b, x * cos (x * y)) ∧
    HasDerivAt (fun t => ∫ x in a..b, sin (x * t)) (∫ x in a..b, x * cos (x * y)) y := by
  have hf : Continuous (Function.uncurry (fun x t : ℝ => sin (x * t))) := by
    exact continuous_sin.comp (continuous_fst.mul continuous_snd)
  have hg : Continuous (Function.uncurry (fun x t : ℝ => x * cos (x * t))) :=
    continuous_fst.mul (continuous_cos.comp (continuous_fst.mul continuous_snd))
  refine ⟨Parameter.values hf a b y, Parameter.values hg a b y, Parameter.fixed hf hg ?_ a b y⟩
  intro x t
  exact (hasDerivAt_const_mul (x := t) x).sin.congr_deriv (by ring)

abbrev DifferentiateTheSineIntegral := example_12_10

theorem p727_l75 (a b y : ℝ) :
    (∫ x in a..b, sin (x * y)) = (if y = 0 then 0 else (cos (a * y) - cos (b * y)) / y) ∧
    (∫ x in a..b, x * cos (x * y)) =
      if y = 0 then (b ^ 2 - a ^ 2) / 2
      else (b * sin (b * y) - a * sin (a * y)) / y +
        (cos (b * y) - cos (a * y)) / y ^ 2 := by
  by_cases hy : y = 0
  · subst y
    simp [integral_id]
  simp only [if_neg hy]
  have h₁ (x : ℝ) (_ : x ∈ uIcc a b) :
      HasDerivAt (fun t => -cos (t * y) / y) (sin (x * y)) x := by
    apply ((hasDerivAt_mul_const (x := x) y).cos.neg.div_const y).congr_deriv
    change -(-sin (x * y) * y) / y = _
    rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ hy]
  have h₂ (x : ℝ) (_ : x ∈ uIcc a b) :
      HasDerivAt (fun t => t * sin (t * y) / y + cos (t * y) / y ^ 2)
        (x * cos (x * y)) x := by
    have h := hasDerivAt_mul_const (x := x) y
    apply ((((hasDerivAt_id' x).fun_mul h.sin).div_const y).fun_add
      (h.cos.div_const (y ^ 2))).congr_deriv
    field_simp
    <;> ring
  have c₁ : Continuous (fun t : ℝ => sin (t * y)) := by fun_prop
  have c₂ : Continuous (fun t : ℝ => t * cos (t * y)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h₁ (c₁.intervalIntegrable a b),
    intervalIntegral.integral_eq_sub_of_hasDerivAt h₂ (c₂.intervalIntegrable a b)]
  constructor <;> ring

abbrev ElementarySineAndWeightedCosineEvaluations := p727_l75

abbrev p728_l35 (u v : ℝ) := ∫ x in (0 : ℝ)..u, v * x ^ 3

abbrev CubicIntegralWithIndependentLimitAndFactor := p728_l35

private theorem cubicPartial (x t : ℝ) :
    HasDerivAt (fun v : ℝ => v * x ^ 3) (x ^ 3) t := hasDerivAt_mul_const _

private theorem cubicContinuous :
    Continuous (Function.uncurry (fun x t : ℝ => t * x ^ 3)) :=
  continuous_snd.mul (continuous_fst.pow 3)

private theorem cubicPartialContinuous :
    Continuous (Function.uncurry (fun x _ : ℝ => x ^ 3)) := continuous_fst.pow 3

theorem p728_l39 (u v : ℝ) :
    OrientedRiemannIntegral (fun x => v * x ^ 3) 0 u (p728_l35 u v) ∧
    HasDerivAt (fun w => p728_l35 w v) (v * u ^ 3) u ∧
    HasDerivAt (p728_l35 u) (∫ x in (0 : ℝ)..u, x ^ 3) v ∧
    OrientedRiemannIntegral (fun x => x ^ 3) 0 u (u ^ 4 / 4) ∧
    (∫ x in (0 : ℝ)..u, x ^ 3) = u ^ 4 / 4 := by
  have h := (p813_l03 cubicContinuous cubicPartialContinuous cubicPartial 0 u v).2
  have he : (∫ x in (0 : ℝ)..u, x ^ 3) = u ^ 4 / 4 := by
    rw [integral_pow]
    norm_num
  refine ⟨Parameter.values cubicContinuous 0 u v, h.1, h.2, ?_, he⟩
  rw [← he]
  exact Parameter.values cubicPartialContinuous 0 u v

abbrev EndpointAndIntegrandPartialsOfTheCubicIntegral := p728_l39

theorem example_12_12 (y : ℝ) :
    HasDerivAt (fun t => ∫ x in (0 : ℝ)..t ^ 2, t * x ^ 3) (9 / 4 * y ^ 8) y := by
  have h := note_276_corrected cubicContinuous cubicPartialContinuous cubicPartial
    (u := fun _ => 0) (du := fun _ => 0) (v := fun t => t ^ 2) (dv := fun t => 2 * t)
    (fun t => hasDerivAt_const t 0) (fun t => by simpa using hasDerivAt_pow 2 t) y
  apply h.congr_deriv
  change (∫ x in (0 : ℝ)..y ^ 2, x ^ 3) + y * (y ^ 2) ^ 3 * (2 * y) - y * 0 ^ 3 * 0 = _
  rw [(p728_l39 (y ^ 2) y).2.2.2.2]
  ring

abbrev ChainRuleForCubicIntegralWithSquaredUpperLimit := example_12_12

theorem exercise_12_3_1 (y : ℝ) :
    (∫ x in (0 : ℝ)..y ^ 2, y * x ^ 3) = y ^ 9 / 4 ∧
    HasDerivAt (fun t => ∫ x in (0 : ℝ)..t ^ 2, t * x ^ 3) (9 / 4 * y ^ 8) y := by
  have he (t : ℝ) : (∫ x in (0 : ℝ)..t ^ 2, t * x ^ 3) = t ^ 9 / 4 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    <;> ring
  refine ⟨he y, ?_⟩
  rw [show (fun t : ℝ => ∫ x in (0 : ℝ)..t ^ 2, t * x ^ 3) = (fun t => t ^ 9 / 4)
    from funext he]
  apply ((hasDerivAt_pow 9 y).div_const 4).congr_deriv
  norm_num
  <;> ring

abbrev DirectEvaluationAndDerivativeOfCubicIntegral := exercise_12_3_1

private def gaussian (x t : ℝ) := exp (-(x ^ 2) * t ^ 2)
private def gaussianPartial (x t : ℝ) := -2 * x ^ 2 * t * exp (-(x ^ 2) * t ^ 2)

private theorem gaussianRule {v dv : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (dv t) t) (y : ℝ) :
    OrientedRiemannIntegral (fun x => gaussian x y) 0 (v y)
      (PartialIntegral gaussian 0 (v y) y) ∧
    OrientedRiemannIntegral (fun x => gaussianPartial x y) 0 (v y)
      (PartialIntegral gaussianPartial 0 (v y) y) ∧
    HasDerivAt (fun t => ∫ x in (0 : ℝ)..v t, gaussian x t)
      ((∫ x in (0 : ℝ)..v y, gaussianPartial x y) + gaussian (v y) y * dv y) y := by
  have hf : Continuous (Function.uncurry gaussian) := by
    change Continuous (fun p : ℝ × ℝ => exp (-(p.1 ^ 2) * p.2 ^ 2))
    fun_prop
  have hg : Continuous (Function.uncurry gaussianPartial) := by
    change Continuous (fun p : ℝ × ℝ => -2 * p.1 ^ 2 * p.2 * exp (-(p.1 ^ 2) * p.2 ^ 2))
    fun_prop
  have hd (x t : ℝ) : HasDerivAt (gaussian x) (gaussianPartial x t) t := by
    apply ((hasDerivAt_pow 2 t).const_mul (-(x ^ 2))).exp.congr_deriv
    unfold gaussianPartial
    norm_num
    <;> ring
  simpa only [mul_zero, sub_zero] using exercise_12_3_3 hf hg hd
    (u := fun _ => 0) (du := fun _ => 0) (fun t => hasDerivAt_const t 0) hv y

theorem exercise_12_3_2_a (y : ℝ) :
    HasDerivAt (fun t => ∫ x in (0 : ℝ)..1, exp (-(x ^ 2) * t ^ 2))
      (∫ x in (0 : ℝ)..1, -2 * x ^ 2 * y * exp (-(x ^ 2) * y ^ 2)) y := by
  simpa only [mul_zero, add_zero, gaussian, gaussianPartial] using
    (gaussianRule (v := fun _ => 1) (dv := fun _ => 0) (fun t => hasDerivAt_const t 1) y).2.2

abbrev GaussianIntegralWithFixedUpperLimit := exercise_12_3_2_a

theorem exercise_12_3_2_b (y : ℝ) :
    HasDerivAt (fun t => ∫ x in (0 : ℝ)..t, exp (-(x ^ 2) * t ^ 2))
      ((∫ x in (0 : ℝ)..y, -2 * x ^ 2 * y * exp (-(x ^ 2) * y ^ 2)) + exp (-(y ^ 4))) y := by
  simpa only [gaussian, gaussianPartial, mul_one, show -(y ^ 2) * y ^ 2 = -(y ^ 4) by ring]
    using (gaussianRule (v := fun t => t) (dv := fun _ => 1) hasDerivAt_id' y).2.2

abbrev GaussianIntegralWithLinearUpperLimit := exercise_12_3_2_b

theorem exercise_12_3_2_c (y : ℝ) :
    HasDerivAt (fun t => ∫ x in (0 : ℝ)..t ^ 3, exp (-(x ^ 2) * t ^ 2))
      ((∫ x in (0 : ℝ)..y ^ 3, -2 * x ^ 2 * y * exp (-(x ^ 2) * y ^ 2)) +
        exp (-(y ^ 8)) * (3 * y ^ 2)) y := by
  have H := (gaussianRule (v := fun t => t ^ 3) (dv := fun t => 3 * t ^ 2)
      (fun t => by simpa using hasDerivAt_pow 3 t) y).2.2
  dsimp only [gaussian, gaussianPartial] at H
  rwa [show -((y ^ 3) ^ 2) * y ^ 2 = -(y ^ 8) by ring] at H

abbrev GaussianIntegralWithCubicUpperLimit := exercise_12_3_2_c

end Bruckner.ElementaryRealAnalysis.Chapter12
