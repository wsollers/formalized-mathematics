import Lebl.BasicAnalysis1.Chapter05.Primitives
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Polynomial Set

section RationalObstruction
variable {K : Type*} [Field K] [CharZero K] {a b : K} {P Q : K[X]}

private lemma noReducedSolution (ha : a ≠ 0) (hb : b ≠ 0) (hq : Q ≠ 0)
    (reduced : IsCoprime P Q)
    (eq : derivative P * Q - P * derivative Q + C a * (P * X) * Q = C b * Q ^ 2) :
    False := by
  -- A pole of a rational solution would acquire an extra order on differentiation.
  have div : Q ∣ derivative Q := by
    apply reduced.symm.dvd_of_dvd_mul_left
    apply (dvd_sub_right (dvd_mul_left Q (derivative P))).mp
    rw [eq_sub_of_add_eq eq]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow_self Q (by decide : 2 ≠ 0)) _) (dvd_mul_left _ _)
  have degree : Q.natDegree = 0 := by
    by_contra pos
    have ne : derivative Q ≠ 0 := fun h => pos (by rw [eq_C_of_derivative_eq_zero h,natDegree_C])
    exact (natDegree_derivative_lt pos).not_ge (natDegree_le_of_dvd div ne)
  have hp : P ≠ 0 := by
    intro h
    rw [h,map_zero,zero_mul,zero_mul,zero_mul,sub_zero,mul_zero,zero_mul,add_zero] at eq
    exact mul_ne_zero (C_ne_zero.mpr hb) (pow_ne_zero _ hq) eq.symm
  have dq : derivative Q = 0 := by rw [eq_C_of_natDegree_eq_zero degree,derivative_C]
  rw [dq,mul_zero,sub_zero] at eq
  -- With constant denominator the linear coefficient raises the degree by one.
  have leading : (C a * (P * X) * Q).natDegree = P.natDegree + 1 := by
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr ha) (mul_ne_zero hp X_ne_zero)) hq,
      natDegree_C_mul ha,natDegree_mul_X hp,degree,add_zero]
  have lower : (derivative P * Q).natDegree < (C a * (P * X) * Q).natDegree := by
    rw [leading]
    apply lt_of_le_of_lt (natDegree_mul_le)
    rw [degree,add_zero]
    exact lt_of_le_of_lt ((natDegree_derivative_le P).trans (Nat.sub_le _ _)) (Nat.lt_succ_self _)
  have impossible := congrArg natDegree eq
  rw [natDegree_add_eq_right_of_natDegree_lt lower,leading,natDegree_C_mul hb,natDegree_pow,
    degree,mul_zero] at impossible
  exact Nat.succ_ne_zero _ impossible

/-- Clearing the denominator of R' + axR = b gives an impossible identity. -/
theorem noRationalLinearSolution (ha : a ≠ 0) (hb : b ≠ 0) (hq : Q ≠ 0) :
    derivative P * Q - P * derivative Q + C a * (P * X) * Q ≠ C b * Q ^ 2 := by
  classical
  intro eq
  let d := EuclideanDomain.gcd P Q
  obtain ⟨p,hp⟩ := EuclideanDomain.gcd_dvd_left P Q
  obtain ⟨q,hq'⟩ := EuclideanDomain.gcd_dvd_right P Q
  change P = d * p at hp
  change Q = d * q at hq'
  have nonzero : d * q ≠ 0 := hq' ▸ hq
  have hd := left_ne_zero_of_mul nonzero
  have reduced : IsCoprime p q := by
    refine ⟨EuclideanDomain.gcdA P Q,EuclideanDomain.gcdB P Q,?_⟩
    apply mul_left_cancel₀ hd
    have bezout : d = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q :=
      EuclideanDomain.gcd_eq_gcd_ab P Q
    calc
      _ = d * p * EuclideanDomain.gcdA P Q + d * q * EuclideanDomain.gcdB P Q := by ring
      _ = _ := by rw [← hp,← hq',← bezout,mul_one]
  apply noReducedSolution ha hb (right_ne_zero_of_mul nonzero) reduced
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  rw [hp,hq',derivative_mul,derivative_mul] at eq
  linear_combination eq

end RationalObstruction

open Real in
/-- Partial obstruction for page 203. Even on a nonempty open interval,
the error function is not a constant plus a rational multiple of the Gaussian. -/
theorem errorFunction_not_rational_gaussian {u v : ℝ} (interval : u < v)
    (P Q : ℝ[X]) (k : ℝ) (regular : ∀ x ∈ Ioo u v, Q.eval x ≠ 0) :
    ¬ EqOn ErrorFunction (fun x => k + P.eval x / Q.eval x * exp (-(x^2))) (Ioo u v) := by
  intro same
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr interval
  have hq : Q ≠ 0 := fun h => regular t ht (by rw [h,eval_zero])
  apply noRationalLinearSolution (P := P) (a := -2) (b := 2 / √π)
    (by norm_num) (by positivity) hq
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Ioo_infinite interval).mono
  intro x hx
  have near := isOpen_Ioo.eventually_mem hx
  have rational := (P.hasDerivAt x).div (Q.hasDerivAt x) (regular x hx)
  have gaussian := ((hasDerivAt_id' x).pow 2).neg.exp
  have equal := (p203_l52.2 x).unique (((rational.mul gaussian).const_add k).congr_of_eventuallyEq
    (near.mono fun _ hy => same hy))
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.div_apply,Pi.neg_apply,Pi.pow_apply] at equal
  change eval x _ = eval x _
  simp only [eval_add,eval_mul,eval_sub,eval_C,eval_X,eval_pow]
  have ne := regular x hx
  have pos := exp_pos (-(x^2))
  have scaled : 2 / √π =
      (eval x (derivative P) * eval x Q - eval x P * eval x (derivative Q)) / eval x Q ^ 2 -
        2 * x * (eval x P / eval x Q) := by
    apply mul_right_cancel₀ pos.ne'
    linear_combination equal
  rw [scaled]
  field_simp
  ring

end Lebl.BasicAnalysis1.Chapter05
