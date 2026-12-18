import Trench.IntroductionToRealAnalysis.Chapter01.Induction
import Trench.IntroductionToRealAnalysis.Chapter01.Extrema
import Mathlib.Analysis.SpecialFunctions.Exp

/-! §1.2. Initial conditions, growth, and explicit solutions. -/

namespace Trench.IntroductionToRealAnalysis.Chapter01

noncomputable section
open Finset

theorem exercise_1_2_7 (s : ℕ → ℝ) (hs : 0 < s 0)
    (step : ∀ n, s (n+1) = 1 - Real.exp (-s n)) (n : ℕ) :
    s (n+1) ∈ Set.Ioo (0 : ℝ) 1 := by
  have f (i : ℕ) (hi : 0 < s i) : s (i+1) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [step]
    exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hi)),
      sub_lt_self _ (Real.exp_pos _)⟩
  induction n with
  | zero => exact f 0 hs
  | succ i ih => exact f _ ih.1

abbrev ExponentialIteration := exercise_1_2_7

theorem exercise_1_2_8_counterexample :
    ∃ (R : ℝ) (x : ℕ → ℝ), 0 < R ∧ 0 < x 0 ∧
      (∀ n, x (n+1) = (R / x n + x n)/2) ∧ ¬(x 1 > x 2 ∧ x 2 > √R) :=
  ⟨1,fun _ => 1,zero_lt_one,zero_lt_one,by intro n; norm_num,by simp⟩

abbrev NewtonFixedPoint := exercise_1_2_8_counterexample

theorem exercise_1_2_8_corrected (R : ℝ) (x : ℕ → ℝ) (hr : 0 < R) (h₀ : 0 < x 0)
    (h : ∀ n, x (n+1) = (R/x n + x n)/2) (n : ℕ) (hn : 1 ≤ n) :
    √R ≤ x (n+1) ∧ x (n+1) ≤ x n ∧
    (x 0 ≠ √R → √R < x (n+1) ∧ x (n+1) < x n) ∧
    x n - √R ≤ (x 0 - √R)^2 / x 0 / 2^n := by
  have hp (k : ℕ) : 0 < x k := by
    induction k with
    | zero => exact h₀
    | succ k ih => rw [h]; positivity
  have root := Real.sqrt_pos.mpr hr
  have sqr := Real.sq_sqrt hr.le
  have err (k : ℕ) : x (k+1)-√R = (x k-√R)^2 / (2*x k) := by
    rw [h]
    have hk := hp k
    field_simp
    <;> nlinarith
  have bound (k : ℕ) (hk : 1 ≤ k) : √R ≤ x k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    apply sub_nonneg.mp
    rw [err j]
    exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hp j).le)
  have half (j : ℕ) (hj : 1 ≤ j) : x (j+1)-√R ≤ (x j-√R)/2 := by
    rw [err]
    have pos := hp j
    apply (div_le_iff₀ (by positivity : 0 < 2*x j)).mpr
    nlinarith [bound j hj]
  refine ⟨bound _ (by omega), by linarith [half n hn,bound n hn], ?_, ?_⟩
  · intro hne
    have strict (j : ℕ) : √R < x (j+1) := by
      apply sub_pos.mp
      rw [err]
      refine div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ?_)) (mul_pos (by norm_num) (hp j))
      induction j with
      | zero => exact hne
      | succ j ih =>
        apply ne_of_gt
        rw [← sub_pos,err]
        exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ih)) (mul_pos (by norm_num) (hp j))
    exact ⟨strict n, by linarith [strict n,half n hn]⟩
  · induction n, hn using Nat.le_induction with
    | base => rw [err 0, pow_one]; apply le_of_eq; ring
    | succ n hn ih =>
      rw [pow_succ (2 : ℝ) n, ← div_div]
      linarith [half n hn]

abbrev NewtonErrorEstimate := exercise_1_2_8_corrected

private theorem factpos (n : ℕ) : 0 < (n.factorial : ℝ) :=
  Nat.cast_pos.mpr (Nat.factorial_pos n)

private theorem twiceFact (n : ℕ) : ((2*(n+1)).factorial : ℝ) =
    (2*(n : ℝ)+2)*(2*n+1)*((2*n).factorial : ℝ) := by
  rw [show 2*(n+1) = 2*n+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
  push_cast; ring

theorem exercise_1_2_9_a (a : ℕ → ℝ) (h : a 1 = 1)
    (step : ∀ n ≥ 1, a (n+1) = a n / (((n : ℝ)+1)*(2*n+1))) :
    ∀ n ≥ 1, a n = 2^n / ((2*n).factorial : ℝ) := by
  refine theorem_1_2_1 _ (by norm_num [h,Nat.factorial]) ?_
  intro n hn ih
  rw [step n hn,ih,twiceFact,pow_succ]
  have := factpos (2*n)
  field_simp
  <;> ring

abbrev EvenFactorialSequence := exercise_1_2_9_a

theorem exercise_1_2_9_b (a : ℕ → ℝ) (h : a 1 = 1)
    (step : ∀ n ≥ 1, a (n+1) = 3*a n / ((2*(n : ℝ)+2)*(2*n+3))) :
    ∀ n ≥ 1, a n = 2*3^n / ((2*n+1).factorial : ℝ) := by
  refine theorem_1_2_1 _ (by norm_num [h,Nat.factorial]) ?_
  intro n hn ih
  have e : ((2*(n+1)+1).factorial : ℝ) =
      (2*(n : ℝ)+3)*(2*n+2)*((2*n+1).factorial : ℝ) := by
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
    push_cast; ring
  rw [step n hn,ih,e,pow_succ]
  have := factpos (2*n+1)
  field_simp
  <;> ring

abbrev OddFactorialSequence := exercise_1_2_9_b

theorem exercise_1_2_9_c (a : ℕ → ℝ) (h : a 1 = 1)
    (step : ∀ n ≥ 1, a (n+1) = (2*(n : ℝ)+1)/(n+1)*a n) :
    ∀ n ≥ 1, a n = ((2*n).factorial : ℝ) / (2^n * (n.factorial : ℝ)^2) := by
  refine theorem_1_2_1 _ (by norm_num [h,Nat.factorial]) ?_
  intro n hn ih
  rw [step n hn,ih,twiceFact,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  have := factpos n
  field_simp
  <;> ring

abbrev ScaledCentralCoefficient := exercise_1_2_9_c

theorem exercise_1_2_9_d (a : ℕ → ℝ) (h : a 1 = 1)
    (step : ∀ n ≥ 1, a (n+1) = (1+1/(n : ℝ))^n*a n) :
    ∀ n ≥ 1, a n = (n : ℝ)^n / (n.factorial : ℝ) := by
  refine theorem_1_2_1 _ (by simp [h]) ?_
  intro n hn ih
  have pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  rw [step n hn,ih,show 1+1/(n : ℝ) = (n+1)/n by field_simp,div_pow,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  have := factpos n
  field_simp

abbrev PowerFactorialSequence := exercise_1_2_9_d

theorem exercise_1_2_10_a (a : ℕ → ℝ) (step : ∀ n ≥ 1, a (n+1) = ((n : ℝ)+1)*a n)
    (n : ℕ) (hn : 1 ≤ n) (h : a n = n.factorial) : a (n+1) = (n+1).factorial := by
  rw [step n hn,h,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]

abbrev FactorialStep := exercise_1_2_10_a

theorem exercise_1_2_10_b (a : ℕ → ℝ) (h : a 1 = 0)
    (step : ∀ n ≥ 1, a (n+1) = ((n : ℝ)+1)*a n) (n : ℕ) (hn : 1 ≤ n) :
    a n ≠ n.factorial := by
  have e : a n = 0 := theorem_1_2_1 (fun i => a i = 0) h
    (fun i hi ih => by rw [step i hi,ih,mul_zero]) n hn
  rw [e]; exact (factpos n).ne

abbrev ZeroStartNeverFactorial := exercise_1_2_10_b

def shiftedTriangle (n : ℕ) : Prop :=
  ∑ i ∈ range n, ((i : ℝ)+1) = ((n : ℝ)+2)*((n : ℝ)-1)/2

theorem exercise_1_2_11_a (n : ℕ) (h : shiftedTriangle n) : shiftedTriangle (n+1) := by
  unfold shiftedTriangle at *
  rw [sum_range_succ,h,Nat.cast_succ]
  ring

abbrev ShiftedTriangleStep := exercise_1_2_11_a

theorem exercise_1_2_11_b (n : ℕ) : ¬shiftedTriangle n := by
  unfold shiftedTriangle
  rw [example_1_2_1]
  intro h; linarith

abbrev ShiftedTriangleFails := exercise_1_2_11_b

theorem exercise_1_2_12 (n : ℕ) :
    8^n / ((2*n).factorial : ℝ) < 1/(n.factorial : ℝ) ↔ 6 ≤ n := by
  rw [div_lt_div_iff₀ (factpos _) (factpos _),one_mul]
  constructor
  · intro h
    by_contra! hn
    interval_cases n <;> norm_num [Nat.factorial] at h
  · intro hn
    induction n, hn using Nat.le_induction with
    | base => norm_num [Nat.factorial]
    | succ n hn ih =>
      rw [twiceFact,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
      have he : (6 : ℝ) ≤ n := by exact_mod_cast hn
      calc
        _ = (8*((n : ℝ)+1)) * (8^n * n.factorial) := by ring
        _ < (8*((n : ℝ)+1)) * (2*n).factorial := mul_lt_mul_of_pos_left ih (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (factpos _).le

abbrev DoubledFactorialThreshold := exercise_1_2_12

theorem exercise_1_2_15 (a : ℕ → ℝ) (h₁ : a 1 = 5) (h₂ : a 2 = 5)
    (step : ∀ i, a (i+3) = a (i+2)+6*a (i+1)) (n : ℕ) (hn : 1 ≤ n) :
    a n = 3^n - (-2)^n := by
  let P (i : ℕ) := a i = 3^i - (-2)^i
  have pair : ∀ i ≥ 1, P i ∧ P (i+1) := by
    refine theorem_1_2_1 _ (by norm_num [P,h₁,h₂]) ?_
    intro i hi h
    refine ⟨h.2,?_⟩
    have e := step (i-1)
    rw [show i-1+3 = i+1+1 by omega,show i-1+2 = i+1 by omega,show i-1+1 = i by omega] at e
    unfold P at *
    rw [e,h.2,h.1]
    simp only [pow_succ]; ring
  exact (pair n hn).1

abbrev TwoRootRecursion := exercise_1_2_15

theorem exercise_1_2_16 (a : ℕ → ℝ) (h₁ : a 1 = 2) (h₂ : a 2 = 0) (h₃ : a 3 = -14)
    (step : ∀ i, a (i+4) = 9*a (i+3)-23*a (i+2)+15*a (i+1)) (n : ℕ) :
    a (n+1) = 3^n - 5^n + 2 := by
  let P (i : ℕ) := a (i+1) = 3^i - 5^i + 2
  have triple (i : ℕ) : P i ∧ P (i+1) ∧ P (i+2) := by
    induction i with
    | zero => norm_num [P,h₁,h₂,h₃]
    | succ i ih =>
      refine ⟨ih.2.1,ih.2.2,?_⟩
      unfold P at *
      rw [step i,ih.2.2,ih.2.1,ih.1]
      simp only [pow_succ]; ring
  exact (triple n).1

abbrev ThreeRootRecursion := exercise_1_2_16

def p026_l25 (f : ℕ → ℝ) := f 1 = 1 ∧ f 2 = 1 ∧ ∀ i, f (i+3) = f (i+2)+f (i+1)

abbrev FibonacciRule := p026_l25

theorem exercise_1_2_17 (f : ℕ → ℝ) (h : FibonacciRule f) (n : ℕ) (hn : 1 ≤ n) :
    f n = ((1+√5)^n - (1-√5)^n)/(2^n*√5) := by
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  let P (i : ℕ) := f i * (2^i*√5) = (1+√5)^i - (1-√5)^i
  have pair (k : ℕ) : P (k+1) ∧ P (k+2) := by
    induction k with
    | zero => constructor <;> norm_num [P,h.1,h.2.1] <;> ring
    | succ k ih =>
      refine ⟨ih.2,?_⟩
      change P (k+3)
      unfold P at *
      have e (x : ℝ) (hx : x^2 = 2*x+4) :
          x^(k+3) = 2*x^(k+2)+4*x^(k+1) := by
        rw [show k+3 = k+1+2 by omega,pow_add,hx,show k+2 = k+1+1 by omega,pow_succ x (k+1)]
        ring
      rw [h.2.2 k,e (1+√5) (by nlinarith),e (1-√5) (by nlinarith)]
      have u := ih.1
      have v := ih.2
      simp only [pow_succ] at u v ⊢
      linarith
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact (eq_div_iff (by positivity)).mpr (pair k).1

abbrev FibonacciClosedForm := exercise_1_2_17

end

end Trench.IntroductionToRealAnalysis.Chapter01
