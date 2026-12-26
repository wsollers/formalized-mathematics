import Tao.Analysis2.Chapter04.TrigonometricExpansion

/-! Theorem 4.7.2 and Exercise 4.7.1 (PDF 103–104). Use the exponential
addition formula and conjugation, and differentiate the two series. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Complex Set
open scoped ComplexConjugate

theorem complexExpZero : complexExp 0 = 1 := by
  simpa only [ofReal_zero,seriesExpZero,ofReal_one] using complexExpReal 0

theorem theorem_4_7_2_e : Real.sin 0 = 0 ∧ Real.cos 0 = 1 := by
  rw [(theorem_4_7_2_f_parts 0).1,(theorem_4_7_2_f_parts 0).2,
    ofReal_zero,mul_zero,complexExpZero,one_re,one_im]
  exact ⟨rfl,rfl⟩

abbrev TrigonometricValuesAtZero := theorem_4_7_2_e

theorem theorem_4_7_2_a (x : ℝ) :
    Real.sin x ^ 2 + Real.cos x ^ 2 = 1 ∧
    Real.sin x ∈ Icc (-1:ℝ) 1 ∧ Real.cos x ∈ Icc (-1:ℝ) 1 := by
  have ht := congrArg Complex.re (exercise_4_6_12_add (I*x) (-(I*x)))
  rw [add_neg_cancel,complexExpZero,← imaginaryExponentialConjugate,mul_re,
    conj_re,conj_im,one_re,← (theorem_4_7_2_f_parts x).1,← (theorem_4_7_2_f_parts x).2] at ht
  refine ⟨by linarith,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    nlinarith [sq_nonneg (Real.sin x),sq_nonneg (Real.cos x)]

abbrev TrigonometricUnitCircle := theorem_4_7_2_a

/-- Exercise 4.7.1. Multiplication by i sends the two components
of iⁿ to the negative imaginary part and the real part respectively.
The factor n+1 in the derivative cancels from (n+1)!. -/
theorem theorem_4_7_2_b (x : ℝ) :
    HasDerivAt Real.sin (Real.cos x) x ∧ HasDerivAt Real.cos (-Real.sin x) x := by
  have sineDerivative : derivativeCoefficients sineCoefficient = cosineCoefficient := by
    funext n
    rw [derivativeCoefficients, sineCoefficient, cosineCoefficient, pow_succ, mul_im, I_im, I_re,
      mul_one, mul_zero, add_zero, Nat.factorial_succ, Nat.cast_mul]
    field_simp
  have cosineDerivative : derivativeCoefficients cosineCoefficient = fun n => -sineCoefficient n := by
    funext n
    rw [derivativeCoefficients, cosineCoefficient, sineCoefficient, pow_succ, mul_re, I_im, I_re,
      mul_zero, mul_one, zero_sub, Nat.factorial_succ, Nat.cast_mul]
    field_simp
  have negativeSine : NumericalSeriesSumsTo
      (terms 0 (fun n => -sineCoefficient n) x) (-Real.sin x) := by
    simpa only [NumericalSeriesSumsTo, terms, PowerTerm, definition_4_1_1, neg_mul,
      Finset.sum_neg_distrib] using (p103_l12_series x).2.neg
  have cosineSum : PowerSeriesSum 0 cosineCoefficient = Real.cos :=
    funext fun y => sumOfConvergentTerms (p103_l12_series y).1
  have sineSum : PowerSeriesSum 0 sineCoefficient = Real.sin :=
    funext fun y => sumOfConvergentTerms (p103_l12_series y).2
  constructor
  · have derivative := theorem_4_1_6_d (a := 0) (c := sineCoefficient) (x := x)
      (by simp [convergenceInterval, p103_l12.2])
    rwa [sineDerivative, cosineSum, sineSum] at derivative
  · have derivative := theorem_4_1_6_d (a := 0) (c := cosineCoefficient) (x := x)
      (by simp [convergenceInterval, p103_l12.1])
    rwa [cosineDerivative, cosineSum, sumOfConvergentTerms negativeSine] at derivative

abbrev TrigonometricDerivatives := theorem_4_7_2_b

theorem p103_l16 :
    Continuous Real.sin ∧ Continuous Real.cos ∧
    Differentiable ℝ Real.sin ∧ Differentiable ℝ Real.cos :=
  ⟨continuous_iff_continuousAt.mpr (fun x => (theorem_4_7_2_b x).1.continuousAt),
    continuous_iff_continuousAt.mpr (fun x => (theorem_4_7_2_b x).2.continuousAt),
    fun x => (theorem_4_7_2_b x).1.differentiableAt,
    fun x => (theorem_4_7_2_b x).2.differentiableAt⟩

abbrev TrigonometricRegularity := p103_l16

theorem theorem_4_7_2_c (x : ℝ) :
    Real.sin (-x) = -Real.sin x ∧ Real.cos (-x) = Real.cos x := by
  rw [(theorem_4_7_2_f_parts (-x)).1,(theorem_4_7_2_f_parts (-x)).2,
    ofReal_neg,mul_neg,← imaginaryExponentialConjugate,conj_re,conj_im,
    (theorem_4_7_2_f_parts x).1,(theorem_4_7_2_f_parts x).2]
  exact ⟨rfl,rfl⟩

abbrev TrigonometricParity := theorem_4_7_2_c

theorem theorem_4_7_2_d (x y : ℝ) :
    Real.cos (x+y) = Real.cos x * Real.cos y - Real.sin x * Real.sin y ∧
    Real.sin (x+y) = Real.sin x * Real.cos y + Real.cos x * Real.sin y := by
  rw [(theorem_4_7_2_f_parts (x+y)).1,(theorem_4_7_2_f_parts (x+y)).2,ofReal_add,mul_add,
    exercise_4_6_12_add,mul_re,mul_im,(theorem_4_7_2_f_parts x).1,(theorem_4_7_2_f_parts x).2,
    (theorem_4_7_2_f_parts y).1,(theorem_4_7_2_f_parts y).2]
  exact ⟨rfl,add_comm _ _⟩

abbrev TrigonometricAddition := theorem_4_7_2_d
abbrev exercise_4_7_1 := And.intro theorem_4_7_2_a (And.intro theorem_4_7_2_b
  (And.intro theorem_4_7_2_c (And.intro theorem_4_7_2_d
    (And.intro theorem_4_7_2_e (And.intro theorem_4_7_2_f theorem_4_7_2_f_parts)))))
abbrev VerifyTrigonometricIdentities := exercise_4_7_1

end

end Tao.Analysis2.Chapter04
