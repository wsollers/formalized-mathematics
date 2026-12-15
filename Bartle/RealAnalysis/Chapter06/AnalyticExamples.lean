import Bartle.RealAnalysis.Chapter06.TaylorEstimates

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Real Set Finset Filter Topology
variable {x a : ℝ}

abbrev AllOrders (D : Jet) := ∀ k x, HasDerivAt (D k) (D (k+1) x) x
abbrev expJet : Jet := fun _ => exp
abbrev sinJet : Jet := fun k => iteratedDeriv k sin
abbrev cosJet : Jet := fun k => iteratedDeriv k cos
theorem expOrders : AllOrders expJet := fun _ _ => Real.hasDerivAt_exp _
theorem sinOrders : AllOrders sinJet := fun k t => by
  rw [sinJet, sinJet, iteratedDeriv_succ]
  exact (differentiable_iteratedDeriv_sin k t).hasDerivAt
theorem cosOrders : AllOrders cosJet := fun k t => by
  rw [cosJet, cosJet, iteratedDeriv_succ]
  exact (differentiable_iteratedDeriv_cos k t).hasDerivAt

theorem expandAt {D : Jet} (H : AllOrders D) (n : ℕ) (h : a ≠ x) :
    ∃ c ∈ uIoo a x, p196_l30 D n a x = D (n+1) c / (n+1).factorial * (x-a)^(n+1) :=
  localTaylor ordConnected_univ (mem_univ _) (mem_univ _) (fun k _ t _ => H k t) h

theorem errorBound {D : Jet} (H : AllOrders D) (n : ℕ) {M : ℝ} (p : 0 ≤ M)
    (B : ∀ t ∈ uIoo a x, |D (n+1) t| ≤ M) :
    |p196_l30 D n a x| ≤ M*(|x-a|^(n+1)/(n+1).factorial) := by
  by_cases h : a = x
  · subst x; rw [(p196_l35 D n a).1,abs_zero]; positivity
  obtain ⟨c,m,e⟩ := expandAt H n h
  rw [e,abs_mul,abs_div,abs_pow,abs_of_pos (by positivity : (0:ℝ) < (n+1).factorial),
    div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (B c m) (by positivity)

theorem example_6_4_2_b : |exp 1-p196_l21 expJet 8 0 1| < 1/100000 ∧
    (∀ n : ℕ, n < 8 → 1/100000 ≤ (3:ℝ)/(n+1).factorial) ∧
    |p196_l21 expJet 8 0 1-2.71828| < 0.000005 ∧ |exp 1-2.71828| < 0.00001 := by
  have B := errorBound expOrders 8 (a := 0) (x := 1) (by norm_num : (0:ℝ) ≤ 3) (by
    intro t ht
    rw [uIoo_of_lt zero_lt_one] at ht
    rw [expJet,abs_of_pos (exp_pos _)]
    exact (exp_lt_exp.mpr ht.2).le.trans exp_one_lt_three.le)
  refine ⟨lt_of_le_of_lt B (by norm_num [Nat.factorial]),fun n h => ?_,?_,?_⟩
  · interval_cases n <;> norm_num [Nat.factorial]
  · norm_num [p196_l21,expJet,sum_range_succ,Nat.factorial]
  rw [abs_lt]; constructor <;> linarith [exp_one_gt_d9,exp_one_lt_d9]

theorem example_6_4_3_a (x : ℝ) : 1-x^2/2 ≤ cos x := Real.one_sub_sq_div_two_le_cos

theorem p198_l24 (h : x ≠ 0) :
    ∃ c ∈ uIoo 0 x, cos x = 1-x^2/2+sin c/6*x^3 := by
  obtain ⟨c,m,e⟩ := expandAt cosOrders 2 h.symm
  norm_num [p196_l30,p196_l21,cosJet,sum_range_succ,Nat.factorial,iteratedDeriv_succ] at e
  exact ⟨c,m,by linarith⟩

theorem exercise_6_4_1 (n : ℕ) (a x : ℝ) (_ : a ≠ 0) :
    iteratedDeriv (2*n) (fun y => cos (a*y)) x = (-1:ℝ)^n*a^(2*n)*cos (a*x) ∧
    iteratedDeriv (2*n+1) (fun y => cos (a*y)) x = (-1:ℝ)^(n+1)*a^(2*n+1)*sin (a*x) := by
  rw [iteratedDeriv_comp_const_mul contDiff_cos,iteratedDeriv_comp_const_mul contDiff_cos,
    Real.iteratedDeriv_even_cos,Real.iteratedDeriv_odd_cos]
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,Pi.one_apply]
  constructor <;> ring

theorem exercise_6_4_2 :
    (∀ x : ℝ, HasDerivAt (fun t => |t^3|) (3*x*|x|) x ∧
      HasDerivAt (fun t => 3*t*|t|) (6*|x|) x) ∧
    (∀ x : ℝ, x ≠ 0 → HasDerivAt (fun t => 6*|t|) (if 0 < x then 6 else -6) x) ∧
    ¬ DifferentiableAt ℝ (fun t : ℝ => 6*|t|) 0 := by
  refine ⟨fun x => ⟨?_,?_⟩,fun x h => ?_,fun h => p171_l22.2 ?_⟩
  · have e : (fun t : ℝ => |t^3|) = fun t => t*(t*|t|) := by
      funext t; rw [abs_pow,pow_succ,sq_abs]; ring
    rw [e]
    convert (hasDerivAt_id' x).mul (exercise_6_1_8_c x) using 1 <;> first | rfl | ring
  · simp_rw [mul_assoc]
    convert (exercise_6_1_8_c x).const_mul 3 using 1 <;> first | rfl | ring
  · rcases lt_or_gt_of_ne h with p|p
    · rw [if_neg p.not_gt]
      apply (by simpa using (hasDerivAt_id' x).neg.const_mul 6 :
        HasDerivAt (fun t => 6*(-t)) (-6) x).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds p] with t ht; rw [abs_of_neg ht]
    rw [if_pos p]
    apply (by simpa using (hasDerivAt_id' x).const_mul 6 :
      HasDerivAt (fun t => 6*t) 6 x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds p] with t ht; rw [abs_of_pos ht]
  convert h.const_mul (1/6:ℝ) using 1 <;> first | rfl | (funext t; ring)

theorem vanishRemainder {D : Jet} (H : AllOrders D) {M : ℝ} (p : 0 ≤ M)
    (B : ∀ n t, t ∈ uIoo a x → |D (n+1) t| ≤ M) :
    Tendsto (fun n => p196_l30 D n a x) atTop (𝓝 0) := by
  have T := ((FloorSemiring.tendsto_pow_div_factorial_atTop |x-a|).comp (tendsto_add_atTop_nat 1)).const_mul M
  rw [mul_zero] at T
  exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact errorBound H n p (B n)) T

theorem exercise_6_4_8 (a x : ℝ) : Tendsto (fun n => p196_l30 expJet n a x) atTop (𝓝 0) :=
  vanishRemainder expOrders (exp_pos (max a x)).le (fun _ t h => by
    rw [expJet,abs_of_pos (exp_pos _)]; exact exp_le_exp.mpr h.2.le)

theorem exercise_6_4_9 (a x : ℝ) : Tendsto (fun n => p196_l30 sinJet n a x) atTop (𝓝 0) :=
  vanishRemainder sinOrders zero_le_one (fun n t _ => abs_iteratedDeriv_sin_le_one _ t)

theorem exercise_6_4_12 (p : |x| ≤ 1) :
    |sin x-(x-x^3/6+x^5/120)| < 1/5040 ∧ (1:ℝ)/5040 < 0.001 := by
  refine ⟨?_,by norm_num⟩
  by_cases h : x = 0
  · norm_num [h]
  obtain ⟨c,m,e⟩ := expandAt sinOrders 6 (Ne.symm h)
  have z := (betweenNe m).1
  obtain ⟨l,r⟩ := abs_le.mp p
  have A : -1 < c ∧ c < 1 := by
    rcases lt_or_gt_of_ne h with u|u
    · rw [uIoo_of_gt u] at m; constructor <;> linarith [m.1,m.2]
    rw [uIoo_of_lt u] at m; constructor <;> linarith [m.1,m.2]
  have w : |cos c| < 1 := by
    rw [abs_of_pos (cos_pos_of_mem_Ioo ⟨by linarith [A.1,pi_gt_three],by linarith [A.2,pi_gt_three]⟩)]
    exact lt_of_le_of_ne (cos_le_one _) (fun q => z ((cos_eq_one_iff_of_lt_of_lt
      (by linarith [A.1,pi_gt_three]) (by linarith [A.2,pi_gt_three])).mp q))
  norm_num [p196_l30,p196_l21,sinJet,sum_range_succ,Nat.factorial,iteratedDeriv_succ] at e
  rw [show sin x-(x-x^3/6+x^5/120) = -cos c*x^7/5040 by linarith,abs_div,abs_mul,abs_neg,abs_pow]
  norm_num
  nlinarith [mul_le_of_le_one_right (abs_nonneg (cos c)) (pow_le_one₀ (abs_nonneg x) p (n := 7))]

theorem exercise_6_4_13 : |exp 1-2.7182818| < 0.00000005 := by
  rw [abs_lt]; constructor <;> linarith [exp_one_gt_d9,exp_one_lt_d9]

abbrev ExponentialTaylor := @example_6_4_2_b
abbrev CosineLowerBound := @example_6_4_3_a
abbrev CosineCubicRemainder := @p198_l24
abbrev ScaledCosineDerivatives := @exercise_6_4_1
abbrev AbsoluteCubeDerivatives := @exercise_6_4_2
abbrev ExponentialRemainderLimit := @exercise_6_4_8
abbrev SineRemainderLimit := @exercise_6_4_9
abbrev SinePolynomialAccuracy := @exercise_6_4_12
abbrev SevenPlacesE := @exercise_6_4_13

end
end Bartle.RealAnalysis.Chapter06
