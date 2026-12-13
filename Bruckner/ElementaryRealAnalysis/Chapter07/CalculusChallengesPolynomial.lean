import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-! §7.13.3 and Note 216. The integrating factor turns the derivative sum
into a nonincreasing function with limit zero at positive infinity. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Polynomial
open scoped Topology

theorem note_216 (p : ℝ[X]) (x : ℝ) :
    (sumIDeriv p).eval x =
      (∑ k ∈ Finset.range (p.natDegree + 1), iteratedDeriv k (fun t => p.eval t) x) ∧
    HasDerivAt (fun t => (sumIDeriv p).eval t) ((sumIDeriv p).eval x - p.eval x) x := by
  constructor
  · have h (k : ℕ) : iteratedDeriv k (fun t => p.eval t) =
        fun t => (derivative^[k] p).eval t := by
      induction k with
      | zero => rw [iteratedDeriv_zero, Function.iterate_zero_apply]
      | succ k ih =>
        rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
        funext t
        exact ((derivative^[k] p).hasDerivAt t).deriv
    rw [sumIDeriv_apply, eval_finsetSum]
    exact Finset.sum_congr rfl fun k _ => (congrFun (h k) x).symm
  · refine ((sumIDeriv p).hasDerivAt x).congr_deriv ?_
    have h := congrArg (fun q : ℝ[X] => q.eval x) (sumIDeriv_eq_self_add p)
    simp only [eval_add] at h
    rw [eq_sub_iff_add_eq, add_comm]
    exact h.symm

abbrev PolynomialDerivativeSumDifferentialEquation := note_216

private theorem polynomialTimesExpNeg (q : ℝ[X]) :
    Tendsto (fun t => q.eval t * Real.exp (-t)) atTop (𝓝 0) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add, add_mul, zero_add] using hp.add hq
  | monomial n a =>
    simpa only [eval_monomial, mul_assoc, mul_zero] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul a

theorem exercise_7_13_3 (p : ℝ[X]) (hp : ∀ t, 0 ≤ p.eval t) (x : ℝ) :
    0 ≤ ∑ k ∈ Finset.range (p.natDegree + 1), iteratedDeriv k (fun t => p.eval t) x := by
  rw [← (note_216 p x).1]
  have hd (t : ℝ) :
      HasDerivAt (fun u => (sumIDeriv p).eval u * Real.exp (-u))
        (-(p.eval t * Real.exp (-t))) t := by
    refine ((note_216 p t).2.fun_mul (hasDerivAt_id' t).fun_neg.exp).congr_deriv ?_
    ring
  have hm : Antitone (fun t => (sumIDeriv p).eval t * Real.exp (-t)) :=
    antitone_of_hasDerivAt_nonpos hd fun t =>
      neg_nonpos.mpr (mul_nonneg (hp t) (Real.exp_pos _).le)
  exact nonneg_of_mul_nonneg_left
    (hm.le_of_tendsto (polynomialTimesExpNeg (sumIDeriv p)) x) (Real.exp_pos _)

abbrev NonnegativePolynomialHasNonnegativeDerivativeSum := exercise_7_13_3

end Bruckner.ElementaryRealAnalysis.Chapter07
