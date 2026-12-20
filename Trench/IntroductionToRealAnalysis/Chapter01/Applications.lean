import Trench.IntroductionToRealAnalysis.Chapter01.Recurrences
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Convert

/-! §1.2. Integration, polynomial coefficients and finite optimization. -/

namespace Trench.IntroductionToRealAnalysis.Chapter01

noncomputable section
open Finset
open scoped Topology

-- The induction on n is `Complex.betaIntegral_eval_nat_add_one_right`.
theorem exercise_1_2_18 (n : ℕ) (r : ℝ) (hr : -1 < r) :
    (∫ y : ℝ in 0..1, y^n * (1-y)^r) =
      (n.factorial : ℝ) / ∏ j ∈ range (n+1), (r+1+j) := by
  have h : 0 < ((r : ℂ)+1).re := by simp; linarith
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal,Complex.ofReal_div,Complex.ofReal_prod]
  simp only [Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
  rw [← Complex.betaIntegral_eval_nat_add_one_right h,← Complex.betaIntegral_symm]
  unfold Complex.betaIntegral
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, add_sub_cancel_right,
    Complex.cpow_natCast,Complex.ofReal_cpow (sub_nonneg.mpr hx.2),
    Complex.ofReal_sub,Complex.ofReal_one]

abbrev BetaMoment := exercise_1_2_18

def p026_l46 (n : ℕ) (j : ℤ) : ℕ := if j < 0 then 0 else n.choose j.toNat

abbrev ExtendedBinomial := p026_l46

theorem p026_l52 (n m : ℕ) :
    ((1 + Polynomial.X : Polynomial ℝ)^n).coeff m = (ExtendedBinomial n m : ℝ) ∧
    ExtendedBinomial n 0 = 1 ∧ ExtendedBinomial n n = 1 ∧
    ExtendedBinomial n (-1) = 0 ∧ ExtendedBinomial n (↑n+1) = 0 := by
  have ht : ((n : ℤ)+1).toNat = n+1 := by omega
  simp [Polynomial.coeff_one_add_X_pow,ExtendedBinomial,p026_l46,ht,
    show ¬ (n : ℤ)+1 < 0 by omega, Nat.choose_succ_self]

abbrev CoefficientInterpretation := p026_l52

theorem p026_l53 (t : ℝ) (n : ℕ) :
    (1+t)^n = ∑ m ∈ range (n+1), (ExtendedBinomial n m : ℝ)*t^m := by
  rw [add_comm,add_pow]
  simp [ExtendedBinomial,p026_l46,mul_comm,not_lt.mpr (Int.natCast_nonneg _)]

abbrev UnitBinomialExpansion := p026_l53

theorem exercise_1_2_19_a (n m : ℕ) (hm : m ≤ n) :
    ExtendedBinomial (n+1) m = ExtendedBinomial n m + ExtendedBinomial n ((m : ℤ)-1) ∧
    (n.choose m : ℝ) = n.factorial / ((m.factorial : ℝ)*(n-m).factorial) := by
  constructor
  · cases m with
    | zero => simp [ExtendedBinomial,p026_l46]
    | succ k =>
      rw [show (↑k.succ : ℤ)-1 = k by omega]
      simp [ExtendedBinomial,p026_l46,Nat.choose_succ_succ,add_comm,
        show ¬ (k : ℤ) < 0 by omega, show ¬ (k : ℤ)+1 < 0 by omega]
  · -- The library proof inducts on the row using `Nat.choose_succ_succ`.
    have h : (n.choose m : ℝ) * m.factorial * (n-m).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
    have pos (k : ℕ) : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
    rw [eq_div_iff (mul_pos (pos m) (pos (n-m))).ne',← mul_assoc]
    exact h

abbrev PascalAndFactorial := exercise_1_2_19_a

theorem exercise_1_2_19_b_counterexample :
    (∑ m ∈ range (0+1), ((-1 : ℤ)^m * Nat.choose 0 m)) ≠ 0 := by simp

abbrev ZerothAlternatingRow := exercise_1_2_19_b_counterexample

theorem exercise_1_2_19_b_corrected (n : ℕ) :
    (∑ m ∈ range (n+1), ((-1 : ℤ)^m * n.choose m)) = (if n = 0 then 1 else 0) ∧
    (∑ m ∈ range (n+1), n.choose m) = 2^n :=
  ⟨Int.alternating_sum_range_choose, Nat.sum_range_choose n⟩

abbrev BinomialRowSums := exercise_1_2_19_b_corrected

theorem exercise_1_2_19_c (x y : ℝ) (n : ℕ) :
    (x+y)^n = ∑ m ∈ range (n+1), x^m*y^(n-m)*(n.choose m : ℝ) :=
  add_pow x y n

abbrev BinomialExpansion := exercise_1_2_19_c

def logPrimitive (n : ℕ) (x : ℝ) :=
  x^n / (n.factorial : ℝ) * (Real.log x - ∑ i ∈ range n, 1/((i : ℝ)+1))

private theorem logStep (n : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (logPrimitive (n+1)) (logPrimitive n x) x := by
  have h := ((hasDerivAt_pow (n+1) x).div_const ((n+1).factorial : ℝ)).mul
    ((Real.hasDerivAt_log hx.ne').sub_const (∑ i ∈ range (n+1), 1/((i : ℝ)+1)))
  convert h using 1 <;> try rfl
  simp only [logPrimitive,Nat.add_sub_cancel,Nat.cast_succ,Nat.factorial_succ,
    Nat.cast_mul,sum_range_succ,pow_succ]
  have pos : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  field_simp
  <;> ring

theorem exercise_1_2_20 (n : ℕ) (x : ℝ) (hx : 0 < x) :
    iteratedDeriv n (logPrimitive n) x = Real.log x := by
  induction n with
  | zero => simp [logPrimitive]
  | succ n ih =>
    have h : deriv (logPrimitive (n+1)) =ᶠ[𝓝 x] logPrimitive n :=
      (lt_mem_nhds hx).mono fun y hy => (logStep n y hy).deriv
    rw [iteratedDeriv_succ',h.iteratedDeriv_eq n,ih]

abbrev RepeatedLogPrimitive := exercise_1_2_20

theorem exercise_1_2_21 (x f g : ℕ → ℝ) (hf : f 1 = x 1) (hg : g 1 = x 1)
    (sf : ∀ i, f (i+2) = f (i+1)+2^i*x (i+2)+|f (i+1)-2^i*x (i+2)|)
    (sg : ∀ i, g (i+2) = g (i+1)+2^i*x (i+2)-|g (i+1)-2^i*x (i+2)|)
    (n : ℕ) :
    ∃ u l, IsGreatest (x '' Set.Icc 1 (n+1)) u ∧ IsLeast (x '' Set.Icc 1 (n+1)) l ∧
      f (n+1) = 2^n*u ∧ g (n+1) = 2^n*l := by
  induction n with
  | zero =>
    refine ⟨x 1,x 1, ?_, ?_, by simp [hf], by simp [hg]⟩
    · simpa using (show IsGreatest {x 1} (x 1) from ⟨rfl, fun _ h => le_of_eq h⟩)
    · simpa using (show IsLeast {x 1} (x 1) from ⟨rfl, fun _ h => ge_of_eq h⟩)
  | succ n ih =>
    obtain ⟨u,l,hu,hl,hf',hg'⟩ := ih
    have inc : x '' Set.Icc 1 (n+1) ⊆ x '' Set.Icc 1 (n+2) :=
      Set.image_mono (Set.Icc_subset_Icc_right (by omega))
    have last : x (n+2) ∈ x '' Set.Icc 1 (n+2) :=
      Set.mem_image_of_mem _ ⟨by omega,le_rfl⟩
    refine ⟨max u (x (n+2)),min l (x (n+2)),⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
    · rcases le_total u (x (n+2)) with h | h
      · rw [max_eq_right h]; exact last
      · rw [max_eq_left h]; exact inc hu.1
    · rintro _ ⟨i,⟨hi,hi'⟩,rfl⟩
      by_cases e : i = n+2
      · rw [e]; exact le_max_right ..
      · exact (hu.2 (Set.mem_image_of_mem x ⟨hi,by omega⟩)).trans (le_max_left ..)
    · rcases le_total l (x (n+2)) with h | h
      · rw [min_eq_left h]; exact inc hl.1
      · rw [min_eq_right h]; exact last
    · rintro _ ⟨i,⟨hi,hi'⟩,rfl⟩
      by_cases e : i = n+2
      · rw [e]; exact min_le_right ..
      · exact (min_le_left ..).trans (hl.2 (Set.mem_image_of_mem x ⟨hi,by omega⟩))
    · rw [sf n,exercise_1_1_1_a,hf',← mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 2^n),
        pow_succ',mul_assoc]
    · rw [sg n,exercise_1_1_1_b,hg',← mul_min_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 2^n),
        pow_succ',mul_assoc]

abbrev ScaledExtremaRecursions := exercise_1_2_21

theorem p027_l77 (a b : ℝ) :
    Real.cos (a-b) - Real.cos (a+b) = 2*Real.sin a*Real.sin b := by
  rw [Real.cos_sub, Real.cos_add]; ring

abbrev CosineDifference := p027_l77

theorem p027_l73_counterexample :
    (2 * Real.sin 0 : ℝ) = 0 ∧ (1 - Real.cos (2 * (1 : ℝ) * 0)) = 0 := by simp

abbrev SineQuotientAtZero := p027_l73_counterexample

theorem exercise_1_2_22 (x : ℝ) (n : ℕ) :
    let s := ∑ i ∈ range n, Real.sin ((2*(i : ℝ)+1)*x)
    s*(2*Real.sin x) = 1-Real.cos (2*(n : ℝ)*x) ∧
    (Real.sin x ≠ 0 → s = (1-Real.cos (2*(n : ℝ)*x))/(2*Real.sin x)) := by
  intro s
  suffices h : s*(2*Real.sin x) = 1-Real.cos (2*(n : ℝ)*x) from
    ⟨h,fun hx => (eq_div_iff (mul_ne_zero (by norm_num) hx)).mpr h⟩
  unfold s
  induction n with
  | zero => simp
  | succ n ih =>
    have e := p027_l77 ((2*(n : ℝ)+1)*x) x
    rw [show (2*(n : ℝ)+1)*x-x = 2*n*x by ring,
      show (2*(n : ℝ)+1)*x+x = 2*(n+1)*x by ring] at e
    rw [sum_range_succ,add_mul,ih,Nat.cast_succ]
    linarith

abbrev OddSineSum := exercise_1_2_22

theorem exercise_1_2_23 (n : ℕ) (a b : Fin n → ℝ) (ha : Monotone a) (hb : Monotone b)
    (σ : Equiv.Perm (Fin n)) :
    (∑ i, (a i-b i)^2) ≤ ∑ i, (a i-b (σ i))^2 := by
  have rearr := (ha.monovary hb).sum_mul_comp_perm_le_sum_mul (σ := σ)
  have perm : (∑ i, b (σ i)^2) = ∑ i, b i^2 := Equiv.sum_comp σ (fun i => b i^2)
  simp_rw [show ∀ x y : ℝ, (x-y)^2 = x^2 - 2*(x*y) + y^2 by intros; ring,
    sum_add_distrib,sum_sub_distrib,← mul_sum]
  linarith

abbrev SortedQuadraticAssignment := exercise_1_2_23

end

end Trench.IntroductionToRealAnalysis.Chapter01
