import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Polynomial Finset

-- PDF 88:46–50. No single exponent kills all the polynomials:
-- applying the kth power of D to Xᵏ gives the constant k!.
theorem exercise_10_3_1_b_obstruction :
    ¬ ∃ k : ℕ, (derivative : Module.End ℝ ℝ[X]) ^ k = 0 := by
  rintro ⟨k, vanishes⟩
  have value := LinearMap.congr_fun vanishes (X ^ k)
  rw [Module.End.pow_apply, iterate_derivative_X_pow_eq_C_mul,
    Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, LinearMap.zero_apply] at value
  exact Nat.factorial_ne_zero k (by exact_mod_cast C_eq_zero.mp value)

-- Each individual polynomial is killed by all sufficiently high powers.
theorem highDerivativeVanishes (P : ℝ[X]) {n : ℕ} (high : P.natDegree < n) :
    (derivative ^ n) P = 0 := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ high).elim
  | succ k =>
    -- After k differentiations only a constant can remain.
    rw [Module.End.pow_apply, Function.iterate_succ_apply']
    apply derivative_of_natDegree_zero
    have bound := natDegree_iterate_derivative P k
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ high)] at bound
    exact Nat.eq_zero_of_le_zero bound

-- As in (10.37), use the terms (aD)ⁱ/i!, here in the algebra of linear
-- operators without any norm on the polynomial space.
def derivativeExponentialSum (a : ℝ) (n : ℕ) : Module.End ℝ ℝ[X] :=
  ∑ i ∈ range (n + 1), (i.factorial : ℝ)⁻¹ • (a • (derivative : Module.End ℝ ℝ[X])) ^ i

private theorem exponentialTermOnMonomial (a : ℝ) (j i : ℕ) :
    ((i.factorial : ℝ)⁻¹ • (a • (derivative : Module.End ℝ ℝ[X])) ^ i) (X ^ j) =
      (C a) ^ i * X ^ (j - i) * (j.choose i : ℝ[X]) := by
  have nonzero : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have coefficient : (i.factorial : ℝ)⁻¹ * (a ^ i * (j.descFactorial i : ℝ)) =
      a ^ i * j.choose i := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_left_comm (a ^ i),
      inv_mul_cancel_left₀ nonzero]
  rw [smul_pow, LinearMap.smul_apply, LinearMap.smul_apply, Module.End.pow_apply,
    iterate_derivative_X_pow_eq_smul, smul_smul (a ^ i), smul_smul, coefficient,
    smul_eq_C_mul, map_mul, map_pow, C_eq_natCast]
  ring

-- The factorial in the exponential leaves exactly the binomial
-- coefficient. Terms beyond the degree contribute zero.
private theorem translateMonomial (a : ℝ) {j n : ℕ} (degree : j ≤ n) :
    derivativeExponentialSum a n (X ^ j) = (X + C a) ^ j := by
  rw [derivativeExponentialSum, LinearMap.sum_apply, add_comm X, add_pow]
  simp_rw [exponentialTermOnMonomial]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ degree))
  intro i _ outside
  have high : j < i := by
    rw [mem_range, not_lt] at outside
    exact outside
  rw [Nat.choose_eq_zero_of_lt high, Nat.cast_zero, mul_zero]

-- A single cutoff n works on the whole subspace of degree at most n.
theorem translateBoundedPolynomial (a : ℝ) (P : ℝ[X]) {n : ℕ} (degree : P.natDegree ≤ n) :
    derivativeExponentialSum a n P = taylor a P := by
  have expansion : P = ∑ j ∈ range (n + 1), P.coeff j • (X ^ j : ℝ[X]) := by
    simpa only [smul_eq_C_mul] using
      P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le degree)
  rw [expansion, map_sum, map_sum]
  apply sum_congr rfl
  intro j member
  rw [map_smul, map_smul, translateMonomial a (Nat.le_of_lt_succ (mem_range.mp member)),
    taylor_apply, X_pow_comp]

-- Choose the degree of the input polynomial as the cutoff.
def polynomialDerivativeExponential (a : ℝ) : Module.End ℝ ℝ[X] where
  toFun P := derivativeExponentialSum a P.natDegree P
  map_add' P Q := by
    simp only [translateBoundedPolynomial a _ le_rfl, map_add]
  map_smul' c P := by
    simp only [translateBoundedPolynomial a _ le_rfl, RingHom.id_apply, map_smul]

theorem exercise_10_3_1_b_corrected (a : ℝ) :
    (∀ P : ℝ[X], ∀ n > P.natDegree, (derivative ^ n) P = 0) ∧
    polynomialDerivativeExponential a = taylor a ∧
    ∀ (P : ℝ[X]) (x : ℝ), (polynomialDerivativeExponential a P).eval x = P.eval (x + a) := by
  have translation : polynomialDerivativeExponential a = taylor a := by
    apply LinearMap.ext
    intro P
    exact translateBoundedPolynomial a P le_rfl
  refine ⟨fun P _ high => highDerivativeVanishes P high, translation, ?_⟩
  intro P x
  rw [translation, taylor_apply, eval_comp, eval_add, eval_X, eval_C]

abbrev PolynomialDifferentiationIsNotNilpotent := exercise_10_3_1_b_obstruction
abbrev TranslationByExponentiatingDifferentiation := exercise_10_3_1_b_corrected

end
end Zorich.MathematicalAnalysis2.Chapter10
