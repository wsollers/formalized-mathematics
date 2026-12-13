import Abbott.UnderstandingAnalysis.Chapter06.Remainders

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
variable {u v : ℕ → ℝ}

noncomputable def binC (r : ℝ) (n : ℕ) := Ring.choose r n*(-1)^n
noncomputable def rootC := binC (1/2)
noncomputable def invC := binC (-1/2)
theorem binExpansion (r : ℝ) (h : |x| < 1) :
    HasSum (fun n => binC r n*x^n) ((1-x)^r) := by
  simpa only [binC,mul_assoc,← mul_pow,neg_one_mul,sub_eq_add_neg] using
    theorem_P181L051 r (by rwa [abs_neg] : |-x| < 1)
theorem binCoefficients (r : ℝ) : binC r = coeff (fun y => (1-y)^r) :=
  exercise_6_6_3 zero_lt_one (fun _ h => convergesOfSum (binExpansion r h).summable)
    (fun _ h => (binExpansion r (abs_lt.mpr h)).tsum_eq)
theorem invStep (n : ℕ) : invC (n+1) = invC n*((2*n+1)/(2*n+2:ℝ)) := by
  have t := Ring.choose_smul_choose (-1/2:ℝ) (Nat.le_succ n)
  simp [Nat.choose_succ_self_right,nsmul_eq_mul] at t
  unfold invC binC
  rw [pow_succ]
  rw [← mul_div_assoc,eq_div_iff (by positivity)]
  linear_combination -2*(-1:ℝ)^n * t
theorem rootStep (n : ℕ) : rootC (n+1) = invC (n+1) - invC n := by
  have t := Ring.choose_succ_succ (-1/2:ℝ) n
  rw [show (-1/2:ℝ)+1 = 1/2 by norm_num] at t
  unfold rootC invC binC
  rw [t,pow_succ]; ring

theorem exercise_6_6_10_b (h : x ∈ Ico (0:ℝ) 1) : HasSum (fun n => invC n*x^n) (1/Real.sqrt (1-x)) := by
  have t := binExpansion (-1/2) (by rw [abs_of_nonneg h.1]; exact h.2 : |x| < 1)
  rw [neg_div,Real.rpow_neg (by linarith [h.2] : 0 ≤ 1-x),← Real.sqrt_eq_rpow] at t
  rw [← neg_div] at t
  rw [one_div]; exact t
abbrev InverseRootSeries := @exercise_6_6_10_b

theorem exercise_6_6_10_a (h : x ∈ Ico (0:ℝ) 1) :
    (x/(1-x) ≤ 1 ↔ x ≤ 1/2) ∧
    (x ≤ 1/2 → HasSum (fun n => invC n*x^n) (1/Real.sqrt (1-x))) := by
  refine ⟨?_,fun _ => exercise_6_6_10_b h⟩
  rw [div_le_iff₀ (by linarith [h.2] : 0 < 1-x)]; constructor <;> intro <;> linarith
abbrev HalfIntervalBound := @exercise_6_6_10_a

theorem exercise_6_7_4 : coeff (fun y => Real.sqrt (1-y)) = rootC ∧ rootC 0 = 1 ∧
    ∀ n : ℕ, rootC (n+1) = -(∏ i ∈ Finset.range n, ((2*i+1:ℝ)/(2*i+2)))/(2*n+2) := by
  have p (n : ℕ) : invC n = ∏ i ∈ Finset.range n, ((2*i+1:ℝ)/(2*i+2)) := by
    induction n with
    | zero => simp [invC,binC]
    | succ n ih => rw [invStep,ih,Finset.prod_range_succ]
  refine ⟨by simp_rw [Real.sqrt_eq_rpow]; exact (binCoefficients _).symm,by simp [rootC,binC],?_⟩
  intro n
  rw [rootStep,invStep,p]; field_simp; ring
abbrev SquareRootCoefficients := @exercise_6_7_4

theorem exercise_6_7_5_a {n : ℕ} (h : x ≠ 0) (p : ContDiffOn ℝ n F (uIcc 0 x))
    (q : DifferentiableOn ℝ (iteratedDerivWithin n F (uIcc 0 x)) (uIoo 0 x)) :
    ∃ y ∈ uIoo 0 x, F x - taylorWithinEval F n (uIcc 0 x) 0 x =
      iteratedDerivWithin (n+1) F (uIcc 0 x) y * (x-y)^n/n.factorial*x :=
  exercise_6_6_9_c h p q
abbrev RootRemainderFormula := @exercise_6_7_5_a

theorem exercise_6_7_5_b (h : |x| < 1) : HasSum (fun n => rootC n*x^n) (Real.sqrt (1-x)) := by
  rw [Real.sqrt_eq_rpow]; exact binExpansion _ h
abbrev RootInterior := @exercise_6_7_5_b

theorem invBounds (n : ℕ) : 0 < invC n ∧ (invC n)^2*(2*n+1) ≤ 1 := by
  induction n with
  | zero => simp [invC,binC]
  | succ n ih =>
    rw [invStep,Nat.cast_succ]
    have h := ih.1
    refine ⟨by positivity,?_⟩
    have d : (2*n+1:ℝ)*(2*(n+1)+1) ≤ (2*n+2)^2 := by nlinarith
    calc
      _ = (invC n)^2*(2*n+1)*((2*n+1)*(2*(n+1)+1))/(2*n+2)^2 := by field_simp
      _ ≤ 1 := (div_le_one (by positivity)).mpr
        ((mul_le_of_le_one_left (by positivity) ih.2).trans d)

theorem exercise_6_7_6_a (n : ℕ) : invC n < 2/Real.sqrt (2*n+1) := by
  rw [lt_div_iff₀ (by positivity)]
  have h : (invC n*Real.sqrt (2*n+1))^2 ≤ 1 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]; exact (invBounds n).2
  nlinarith
abbrev OddEvenProductBound := @exercise_6_7_6_a

theorem exercise_6_7_6_b : Summable (fun n => |rootC n|) := by
  apply (summable_nat_add_iff 1).mp
  apply summable_of_sum_range_le (c := invC 0) (fun _ => abs_nonneg _)
  intro n
  have h (i : ℕ) : |rootC (i+1)| = invC i - invC (i+1) := by
    rw [rootStep,abs_of_nonpos,neg_sub]
    rw [invStep,sub_nonpos]
    exact mul_le_of_le_one_right (invBounds i).1.le ((div_le_one (by positivity)).mpr (by linarith))
  simp_rw [h]
  rw [Finset.sum_range_sub']
  exact sub_le_self _ (invBounds n).1.le
abbrev AbsoluteRootSeries := @exercise_6_7_6_b

theorem exercise_6_7_6_c (h : |x| ≤ 1) : HasSum (fun n => rootC n*x^n) (Real.sqrt (1-x)) := by
  have t : UniformSeries (powers rootC) (value rootC) (Icc (-1) 1) := by
    have s := theorem_6_5_2 (u := rootC) (a := 1) (by simpa using exercise_6_7_6_b)
    rw [abs_one] at s; exact s
  have k : EqOn (value rootC) (fun y => Real.sqrt (1-y)) (Ioo (-1) 1) :=
    fun _ hy => (exercise_6_7_5_b (abs_lt.mpr hy)).tsum_eq
  have e := k.of_subset_closure (theorem_6_4_2 (fun n => by unfold powers; fun_prop) t)
    (by fun_prop) Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)])
    (abs_le.mp h)
  rw [← show value rootC x = Real.sqrt (1-x) from e]
  apply Summable.hasSum
  apply Summable.of_norm_bounded exercise_6_7_6_b
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) h)
abbrev RootEndpoints := @exercise_6_7_6_c

end Abbott.UnderstandingAnalysis.Chapter06
