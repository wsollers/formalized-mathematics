import Zorich.MathematicalAnalysis1.Chapter05.Taylor
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases

namespace Zorich.MathematicalAnalysis1.Midterms
noncomputable section
open Filter Topology Real Asymptotics Chapter03
open scoped Matrix

-- 565:3-7 Evaluate the first three coefficients for all six parameters, in their printed order.
theorem midterm_1_6 :
    let c := fun a : ℝ => (falling a 0, falling a 1, falling a 2/2)
    [(-1:ℝ),-1/2,0,1/2,1,3/2].map c =
      [(1,-1,1),(1,-1/2,3/8),(1,0,0),(1,1/2,-1/8),(1,1,0),(1,3/2,3/8)] := by
  norm_num [falling,Finset.prod_range_succ]
abbrev SixNewtonRows := @midterm_1_6

-- 565:8-10 The same falling products give every coefficient for arbitrary real order on the unit disk.
abbrev midterm_1_6_newton := @Chapter05.example_5_3_10
abbrev GeneralNewtonRow := @midterm_1_6_newton

-- 565:11-13 All logarithm coefficients starting at degree one; exponentiation recovers the argument.
theorem midterm_1_7 {x : ℝ} (h : |x| < 1) :
    HasSum (fun i : ℕ => (-1)^i*x^(i+1)/(i+1)) (log (1+x)) ∧
    HasSum (fun i : ℕ => log (1+x)^i/i.factorial) (1+x) := by
  refine ⟨Chapter05.example_5_3_9 h,?_⟩
  simpa [exp_log (show 0 < 1+x by linarith [(abs_lt.mp h).1])] using p165_l29 (log (1+x))
abbrev LogarithmAndInverseSeries := @midterm_1_7

private lemma stopExp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (h : A^k = 0) :
    NormedSpace.exp A = ∑ i ∈ Finset.range k, (i.factorial : ℝ)⁻¹ • A^i := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  apply tsum_eq_sum
  intro i hi
  rw [pow_eq_zero_of_le (not_lt.mp (mt Finset.mem_range.mpr hi)) h,smul_zero]

-- 565:14-23 The zero two-by-two matrix exponentiates to the identity.
theorem midterm_1_8_zero : NormedSpace.exp (0 : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
  NormedSpace.exp_zero
abbrev ZeroMatrixExponential := @midterm_1_8_zero

-- 565:24-30 Square-zero Jordan block.
theorem midterm_1_8_pair :
    NormedSpace.exp (!![0,1;0,0] : Matrix (Fin 2) (Fin 2) ℝ) = !![1,1;0,1] := by
  rw [stopExp _ 2 (by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, Matrix.mul_apply,Fin.sum_univ_two])]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Finset.sum_range_succ,Matrix.one_apply]
abbrev ShearExponential := @midterm_1_8_pair

-- 565:31-43 The second superdiagonal receives coefficient one half.
theorem midterm_1_8_triple :
    NormedSpace.exp (!![0,1,0;0,0,1;0,0,0] : Matrix (Fin 3) (Fin 3) ℝ) =
      !![1,1,1/2;0,1,1;0,0,1] := by
  rw [stopExp _ 3 (by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [pow_succ, Matrix.mul_apply,Fin.sum_univ_three,show (2 : Fin 3) = (1 : Fin 2).succ by decide] <;> first | left; rfl | right; rfl | rfl)]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Finset.sum_range_succ,Nat.factorial,Matrix.one_apply,pow_two,
      Matrix.mul_apply,Fin.sum_univ_three,show (2 : Fin 3) = (1 : Fin 2).succ by decide]
abbrev ThreeStageExponential := @midterm_1_8_triple

-- 565:44-56 The entries on the diagonal become e, e² and e³.
theorem midterm_1_8_diagonal :
    NormedSpace.exp (Matrix.diagonal ![(1:ℝ),2,3]) =
      Matrix.diagonal ![exp 1,exp 2,exp 3] := by
  rw [Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp]
  fin_cases i <;> exact congrFun Real.exp_eq_exp_ℝ.symm _
abbrev DiagonalExponential := @midterm_1_8_diagonal

private def prefixExp (x : ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, x^i/i.factorial

private lemma prefixStep (x : ℝ) (n : ℕ) :
    prefixExp x (n+1) = prefixExp x n + x^n/n.factorial := Finset.sum_range_succ _ _

-- 565:57-58 Seventeen terms suffice uniformly. Sixteen or fewer fail at the right endpoint.
theorem midterm_1_9 :
    (∀ x ∈ Set.Icc (-3:ℝ) 5, |exp x-prefixExp x 17| < 1/100) ∧
    ∀ n ≤ 16, 1/100 < |exp 5-prefixExp 5 n| := by
  constructor
  · intro x hx
    have k : |x| ≤ 5 := abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
    let b := fun n : ℕ => (5:ℝ)^n/n.factorial
    have e (n : ℕ) (hn : 17 ≤ n) :
        |prefixExp x n-prefixExp x 17| + 2*b n ≤ 2*b 17 := by
      induction n,hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        have a : |x^n/n.factorial| ≤ b n := by
          rw [abs_div,abs_pow,abs_of_pos (by positivity : 0 < (n.factorial:ℝ))]
          unfold b; gcongr
        have c : 2*b (n+1) ≤ b n := by
          unfold b; rw [Nat.factorial_succ,pow_succ]; push_cast
          field_simp
          have u : (17:ℝ) ≤ n := by exact_mod_cast hn
          nlinarith [mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (5:ℝ)^n)]
        rw [prefixStep,add_sub_right_comm]
        apply (add_le_add (abs_add_le _ _) c).trans
        apply (add_le_add_left (add_le_add_right a _) _).trans
        simpa only [two_mul, add_assoc] using ih
    have t := ((p165_l29 x).tendsto_sum_nat.sub_const (prefixExp x 17)).abs
    refine lt_of_le_of_lt (le_of_tendsto t ?_) (show 2*b 17 < 1/100 by norm_num [b,Nat.factorial])
    filter_upwards [eventually_ge_atTop 17] with n hn
    exact le_trans (le_add_of_nonneg_right (by unfold b; positivity)) (e n hn)
  · intro n hn
    have m : Monotone (prefixExp 5) :=
      monotone_nat_of_le_succ fun i => by rw [prefixStep]; exact le_add_of_nonneg_right (by positivity)
    have a : prefixExp 5 22 ≤ exp 5 := Real.sum_le_exp_of_nonneg (by norm_num) _
    have b : 1/100 < prefixExp 5 22-prefixExp 5 16 := by
      norm_num [prefixExp,Finset.sum_range_succ,Nat.factorial]
    exact lt_of_lt_of_le (by linarith [m hn] : 1/100 < exp 5-prefixExp 5 n) (le_abs_self _)
abbrev LeastUniformExponentialCount := @midterm_1_9

-- 565:59-62 Divide the sine and cosine expansions, retaining the first three nonzero terms.
theorem midterm_1_10 :
    (fun t : ℝ => tan t-(t+t^3/3+2*t^5/15)) =o[𝓝 0] (fun t => t^5) := by
  have s := (p165_l102 (m := 5) (by norm_num) (p165_l76 2)).tendsto_div_nhds_zero
  have c := (p165_l102 (m := 5) (by norm_num) (p165_l69 2)).tendsto_div_nhds_zero
  let p := fun t : ℝ => t+t^3/3+2*t^5/15
  have q : Tendsto p (𝓝 0) (𝓝 0) := by
    simpa [p] using (show Continuous p by unfold p; fun_prop).tendsto (0:ℝ)
  have r : Tendsto (fun t : ℝ => t^2*(19/360-t^2/180)) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => t^2*(19/360-t^2/180)) by fun_prop).tendsto (0:ℝ)
  have a := ((s.sub (q.mul c)).add r).div (continuous_cos.tendsto 0) (by simp)
  norm_num at a
  apply (isLittleO_iff_tendsto' (.of_forall fun t h => by
    have : t = 0 := by simpa using h
    simp [this])).mpr
  apply a.congr'
  filter_upwards [(continuous_cos.tendsto 0).eventually (eventually_ne_nhds (by simp : cos 0 ≠ 0))]
    with t ht
  by_cases ht' : t = 0
  · simp [ht',p]
  norm_num [p,tan_eq_sin_div_cos,Finset.sum_range_succ,Nat.factorial]
  field_simp; ring
abbrev TangentThreeTerms := @midterm_1_10

-- 565:66-77 The expression is the reciprocal of the earlier Euler error power.
theorem midterm_1_12 :
    Tendsto (fun x : ℝ => (exp 1*(1+1/x)^(-x))^x) atTop (𝓝 (exp (1/2))) := by
  have h := (example_3_2_45.mono_left (show atTop ≤ infinityBase from le_sup_left)).inv₀
    (exp_pos _).ne'
  rw [← exp_neg,show -(-1/2:ℝ) = 1/2 by norm_num] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [← Real.inv_rpow (by positivity),Real.rpow_neg (by positivity)]
  simp [mul_comm]
abbrev ReciprocalEulerLimit := @midterm_1_12

end
end Zorich.MathematicalAnalysis1.Midterms
