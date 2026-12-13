import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! §7.3.4. Polynomials, rational functions, and coefficient recovery by differentiation. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Polynomial Set
open scoped Topology

theorem example_7_15 (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t => p.eval t) (p.derivative.eval x) x ∧
      p.derivative.eval x =
        ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ((k : ℝ) * x ^ (k - 1)) ∧
      Differentiable ℝ (fun t => p.eval t) := by
  have he : (fun t => p.eval t) = fun t =>
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * t ^ k :=
    funext fun t => eval_eq_sum_range t
  have ht := HasDerivAt.fun_sum (u := Finset.range (p.natDegree + 1))
    (A := fun k t => p.coeff k * t ^ k) (A' := fun k => p.coeff k * ((k : ℝ) * x ^ (k - 1)))
    (x := x) (fun k _ => (hasDerivAt_pow k x).const_mul (p.coeff k))
  rw [← he] at ht
  exact ⟨p.hasDerivAt x, (p.hasDerivAt x).unique ht, p.differentiable⟩

abbrev DifferentiatePolynomialsTermByTerm := example_7_15

/-- Keep the presented denominator: cancellation cannot fill a deleted point. -/
def p442_l21 (r : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∃ p q : ℝ[X], q ≠ 0 ∧ D = {x | q.eval x ≠ 0} ∧
    EqOn r (fun x => p.eval x / q.eval x) D

abbrev RationalFunctionOnItsPresentedDomain := p442_l21

theorem example_7_16 (p q : ℝ[X]) {x : ℝ} (hx : q.eval x ≠ 0) :
    HasDerivAt (fun t => p.eval t / q.eval t)
      ((p.derivative.eval x * q.eval x - p.eval x * q.derivative.eval x) / q.eval x ^ 2) x :=
  (example_7_15 p x).1.fun_div (example_7_15 q x).1 hx

abbrev DifferentiateAPolynomialQuotientOffItsPoles := example_7_16

theorem p442_l36 {r : ℝ → ℝ} {D : Set ℝ} (hr : p442_l21 r D) :
    DifferentiableOn ℝ r D ∧ p442_l21 (deriv r) D := by
  obtain ⟨p, q, hq, rfl, he⟩ := hr
  have hd (x : ℝ) (hx : q.eval x ≠ 0) :
      HasDerivAt r
        ((p.derivative.eval x * q.eval x - p.eval x * q.derivative.eval x) / q.eval x ^ 2) x := by
    refine (example_7_16 p q hx).congr_of_eventuallyEq ?_
    filter_upwards [(q.hasDerivAt x).continuousAt.eventually_ne hx] with t ht
    exact he ht
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,
    p.derivative * q - p * q.derivative, q ^ 2, pow_ne_zero 2 hq, ?_, ?_⟩
  · ext x
    simp [eval_pow]
  · intro x hx
    simp only [eval_sub, eval_mul, eval_pow]
    exact (hd x hx).deriv

abbrev RationalDerivativePreservesTheExactDomain := @p442_l36

private theorem iteratedEval (p : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (fun t => p.eval t) = fun t => (derivative^[k] p).eval t := by
  induction k with
  | zero => rw [iteratedDeriv_zero, Function.iterate_zero_apply]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext x
    exact (example_7_15 (derivative^[k] p) x).1.deriv

theorem exercise_7_3_23 (p : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (fun t => p.eval t) 0 = (k.factorial : ℝ) * p.coeff k ∧
      (p.natDegree < k → iteratedDeriv k (fun t => p.eval t) 0 = 0) := by
  simp only [iteratedEval]
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul]
  exact ⟨rfl, fun hk => by rw [coeff_eq_zero_of_natDegree_lt hk, mul_zero]⟩

abbrev PolynomialDerivativeSequenceAtZero := exercise_7_3_23

theorem note_179 (p : ℝ[X]) (k : ℕ) :
    p.coeff k = iteratedDeriv k (fun t => p.eval t) 0 / k.factorial := by
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [(exercise_7_3_23 p k).1, mul_div_cancel_left₀ _ hk]

abbrev RecoverCoefficientsByFactorialDivision := note_179

/-- The shift `a = 1` gives the sequence requested in Exercise 7.3.24. -/
theorem note_180 (a : ℝ) (n k : ℕ) :
    iteratedDeriv k (fun t : ℝ => (a + t) ^ n) 0 = (n.descFactorial k : ℝ) * a ^ (n - k) := by
  have he : (fun t : ℝ => (a + t) ^ n) = fun t => ((X + C a) ^ n).eval t := by
    funext t
    simp [add_comm]
  rw [he, iteratedEval, iterate_derivative_X_add_pow]
  dsimp only
  rw [eval_smul]
  simp [nsmul_eq_mul]

abbrev RepeatedDerivativesOfAShiftedPowerAtZero := note_180

private theorem translatedPowerCoeff (p : ℝ[X]) (a : ℝ) (n k : ℕ)
    (he : ∀ x, p.eval x = (a + x) ^ n) :
    p.coeff k = (n.choose k : ℝ) * a ^ (n - k) := by
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [note_179, funext he, note_180, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, mul_assoc, mul_div_cancel_left₀ _ hk]

theorem exercise_7_3_24 (p : ℝ[X]) (n : ℕ) (he : ∀ x, p.eval x = (1 + x) ^ n) (k : ℕ) :
    p.coeff k = (n.choose k : ℝ) := by
  simpa only [one_pow, mul_one] using translatedPowerCoeff p 1 n k he

abbrev BinomialCoefficientsFromTheDerivativeSequence := exercise_7_3_24

theorem note_180_binomial (a b : ℝ) (n : ℕ) :
    (a + b) ^ n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a ^ (n - k) * b ^ k := by
  let p : ℝ[X] := (X + C a) ^ n
  have he (x : ℝ) : p.eval x = (a + x) ^ n := by simp [p, add_comm]
  have hn : p.natDegree ≤ n := by
    have h : p.natDegree ≤ n * (X + C a).natDegree := natDegree_pow_le
    simpa only [natDegree_X_add_C, mul_one] using h
  rw [← he b, eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [translatedPowerCoeff p a n k he]

abbrev BinomialExpansionProvedByDifferentiation := note_180_binomial

end Bruckner.ElementaryRealAnalysis.Chapter07
