import Bartle.RealAnalysis.Chapter08.Interchange
import Bartle.RealAnalysis.Chapter03.Numerics
import Bartle.RealAnalysis.Chapter06.AnalyticExamples
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace Bartle.RealAnalysis.Chapter08
noncomputable section
open Set Filter Topology Real Chapter03 Chapter06 Chapter07
open Finset (range sum_range_succ sum_range_succ' sum_range_add)
variable {a b x y A r : ℝ} {m n : ℕ} {f g : ℝ → ℝ}

abbrev mon (k : ℕ) (x : ℝ) := x^k/(k.factorial:ℝ)
def p252_l21 (n : ℕ) (x : ℝ) := ∑ k ∈ range (n+1), mon k x
abbrev ExpSection := @p252_l21

lemma monD (n : ℕ) (x : ℝ) : HasDerivAt (mon (n+1)) (mon n x) x := by
  convert (hasDerivAt_pow (n+1) x).div_const ((n+1).factorial:ℝ) using 1
  all_goals first | rfl | (simp only [mon,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul]; field_simp)

lemma monC (k : ℕ) : Continuous (mon k) := by unfold mon; fun_prop
lemma expC (k : ℕ) : Continuous (ExpSection k) := by
  unfold ExpSection p252_l21 mon; fun_prop

theorem p252_l19 (n : ℕ) (x : ℝ) :
    HasDerivAt (ExpSection (n+1)) (ExpSection n x) x := by
  have h := HasDerivAt.fun_sum (u := range (n+1)) (fun k _ => monD k x)
  rw [show ExpSection (n+1) = fun t => (∑ k ∈ range (n+1), mon (k+1) t)+1 by
    ext t; simp [ExpSection,p252_l21,sum_range_succ',mon]]
  exact h.add_const 1
abbrev ExpSectionDerivative := @p252_l19

lemma primitive {u v : ℝ → ℝ} (d : ∀ x, HasDerivAt u (v x) x) (c : Continuous v) (a b : ℝ) :
    J v a b = u b-u a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x) (c.intervalIntegrable _ _)

lemma orientedC (c : Continuous f) (a b : ℝ) : Oriented f a b := by
  rcases eq_or_ne a b with h|h
  · exact Or.inl h
  exact Or.inr (theorem_7_2_6 (min_lt_max.mpr h) c.continuousOn)

theorem p252_l08 (n : ℕ) (x : ℝ) :
    ExpSection 1 x = 1+x ∧ Continuous (ExpSection n) ∧
    Oriented (ExpSection n) 0 x ∧ ExpSection n 0 = 1 ∧
    ExpSection (n+1) x = 1+J (ExpSection n) 0 x := by
  have z (k : ℕ) : ExpSection k 0 = 1 := by
    rw [ExpSection,p252_l21,sum_range_succ']; simp [mon]
  refine ⟨by norm_num [ExpSection,p252_l21,sum_range_succ,mon],expC n,orientedC (expC n) _ _,
    z n,?_⟩
  rw [primitive (p252_l19 n) (expC n),z]; ring
abbrev ExpSectionIntegralRecursion := @p252_l08

lemma monStep (i : ℕ) (A : ℝ) : mon (i+1) A = mon i A * (A/(i+1:ℝ)) := by
  simp only [mon,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp <;> ring

lemma geometricTail {u : ℕ → ℝ} {v : ℕ → ℝ} (n k : ℕ) (p : 0 ≤ r)
    (h : ∀ i ≥ n, |u i| ≤ v i) (s : ∀ i ≥ n, v (i+1) ≤ v i*r) :
    |(∑ i ∈ range (n+k), u i) - ∑ i ∈ range n, u i| ≤ v n * ∑ i ∈ range k, r^i := by
  have t (i : ℕ) : v (n+i) ≤ v n*r^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,← mul_assoc]
      exact (s (n+i) (by omega)).trans (mul_le_mul_of_nonneg_right ih p)
  rw [sum_range_add,add_sub_cancel_left,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => (h _ (by omega)).trans (t i))

lemma monBound (l : |x| ≤ A) (i : ℕ) : |mon i x| ≤ mon i A := by
  rw [mon,abs_div,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i.factorial)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) l _) (by positivity)

theorem geomPartial_lt {r : ℝ} (p : 0 < r) (q : r < 1) (k : ℕ) :
    ∑ i ∈ range k, r^i < (1-r)⁻¹ := by
  rw [← one_div,lt_div_iff₀ (sub_pos.mpr q),geom_sum_mul_neg]
  linarith [pow_pos p k]

theorem p252_l40 (p : 0 < A) (q : |x| ≤ A) (l : 2*A < n) (h : n < m) :
    |ExpSection m x-ExpSection n x| ≤ mon (n+1) A * ∑ i ∈ range (m-n), (A/n)^i ∧
    mon (n+1) A * (∑ i ∈ range (m-n), (A/n)^i) <
      mon (n+1) A * (1-A/n)⁻¹ ∧ (1-A/(n:ℝ))⁻¹ < 2 := by
  have N : (0:ℝ) < n := by linarith
  have t : A/n < (1:ℝ)/2 := (div_lt_iff₀ N).mpr (by linarith)
  have u : 0 < A/n := by positivity
  refine ⟨?_,mul_lt_mul_of_pos_left (geomPartial_lt u (by linarith) _) (by unfold mon; positivity),?_⟩
  · unfold ExpSection p252_l21
    rw [show m+1 = n+1+(m-n) by omega]
    apply geometricTail (v := fun i => mon i A) _ _ u.le (fun i _ => monBound q i)
    intro i hi
    rw [monStep]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left p.le N
      (by exact_mod_cast show n ≤ i+1 by omega)) (by unfold mon; positivity)
  rw [inv_eq_one_div,div_lt_iff₀ (by linarith)]; linarith
abbrev ExpFiniteTailComparison := @p252_l40

theorem p252_l47 (p : 0 < A) :
    Lim (fun n => mon n A) 0 ∧ UniformLimit ExpSection exp (Icc (-A) A) ∧
    Pointwise ExpSection exp univ := by
  have t (x : ℝ) : HasSum (fun i => mon i x) (exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  refine ⟨(t A).summable.tendsto_atTop_zero,?_,fun x _ =>
    (tendsto_add_atTop_iff_nat 1).mpr (t x).tendsto_sum_nat⟩
  have h := tendstoUniformlyOn_tsum_nat (f := mon) (s := Icc (-A) A) (t A).summable
    (fun i x hx => by rw [Real.norm_eq_abs]; exact monBound (abs_le.mpr hx) i)
  simp_rw [fun x => (t x).tsum_eq] at h
  exact h.seq_tendstoUniformlyOn (fun n => n+1) (tendsto_add_atTop_nat 1)
abbrev UniformExpSeries := @p252_l47

theorem p252_l57 (p : 0 < A) :
    UniformLimit (fun n => deriv (ExpSection n)) exp (Icc (-A) A) := by
  apply p241_l60.mpr
  intro ε t
  obtain ⟨k,q,r⟩ := p241_l60.mp (p252_l47 p).2.1 ε t
  refine ⟨k+1,by omega,fun n h x hx => ?_⟩
  cases n with
  | zero => omega
  | succ n => rw [(p252_l19 n x).deriv]; exact r n (by omega) x hx
abbrev UniformExpDerivativeSeries := @p252_l57

theorem theorem_8_3_1 : ∃ E : ℝ → ℝ, (∀ x, HasDerivAt E (E x) x) ∧ E 0 = 1 ∧
    Pointwise ExpSection E univ := ⟨exp,Real.hasDerivAt_exp,exp_zero,(p252_l47 one_pos).2.2⟩
abbrev NormalizedExponentialExists := @theorem_8_3_1

theorem corollary_8_3_2 (n : ℕ) :
    iteratedDeriv n exp = exp ∧ Differentiable ℝ (iteratedDeriv n exp) := by
  suffices h : iteratedDeriv n exp = exp from ⟨h,h.symm ▸ differentiable_exp⟩
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ,ih]; exact funext fun t => (Real.hasDerivAt_exp t).deriv
abbrev AllExponentialOrders := @corollary_8_3_2

theorem p253_l08 (h : 0 < x) : StrictMono (fun n => ExpSection n x) ∧
    ∀ n, ExpSection n x < exp x := by
  have t : StrictMono (fun n => ExpSection n x) := strictMono_nat_of_lt_succ fun i => by
    simp only [ExpSection,p252_l21]
    rw [sum_range_succ _ (i+1)]
    exact lt_add_of_pos_right _ (by unfold mon; positivity)
  exact ⟨t,fun n => (t (Nat.lt_succ_self n)).trans_le (sum_le_exp_of_nonneg h.le _)⟩
abbrev PositiveExponentialSections := @p253_l08

theorem corollary_8_3_3 (p : 0 < x) : 1+x < exp x := by
  rw [add_comm]; exact add_one_lt_exp p.ne'
abbrev StrictExponentialTangent := @corollary_8_3_3

theorem p253_l28 (h : ∀ x, HasDerivAt f (f x) x) (z : f a = 0) (x : ℝ) :
    ∃ K > 0, ∀ n : ℕ, ∃ c ∈ uIcc a x, f x = f c * mon (n+1) (x-a) ∧
      |f x| ≤ K * mon (n+1) |x-a| := by
  have C : Continuous f := continuous_iff_continuousAt.mpr fun y => (h y).continuousAt
  obtain ⟨K,p,b⟩ := Chapter05.theorem_5_3_2 (C.continuousOn (s := uIcc a x))
  refine ⟨K,p,fun n => ?_⟩
  by_cases e : a = x
  · subst x; exact ⟨a,by simp,by simp [z],by simp [z,mon]⟩
  obtain ⟨c,m,r⟩ := expandAt (D := fun _ => f) (fun _ t => h t) n e
  simp [p196_l30,p196_l21,z] at r
  have i := uIoo_subset_uIcc_self m
  have t : f x = f c * mon (n+1) (x-a) := by rw [r,mon]; ring
  refine ⟨c,i,t,?_⟩
  rw [t,abs_mul]
  exact mul_le_mul (b c i) (monBound le_rfl _) (abs_nonneg _) p.le
abbrev ZeroInitialTaylorControl := @p253_l28

lemma zeroSolution (h : ∀ x, HasDerivAt f (f x) x) (z : f a = 0) (x : ℝ) : f x = 0 := by
  obtain ⟨K,p,t⟩ := p253_l28 h z x
  have l := (Real.summable_pow_div_factorial |x-a|).tendsto_atTop_zero
  have u := (l.comp (tendsto_add_atTop_nat 1)).const_mul K
  rw [mul_zero] at u
  exact abs_nonpos_iff.mp (ge_of_tendsto u (Eventually.of_forall fun n => by
    obtain ⟨_,_,_,q⟩ := t n; exact q))

theorem theorem_8_3_4 (d : ∀ x, HasDerivAt f (f x) x) (z : f 0 = 1) :
    f = exp := by
  ext x
  exact sub_eq_zero.mp (zeroSolution (f := f-exp) (a := 0)
    (fun t => (d t).sub (Real.hasDerivAt_exp t)) (by simp [z]) x)
abbrev NormalizedExponentialUnique := @theorem_8_3_4

abbrev definition_8_3_5 := Real.exp
abbrev NaturalExponential := @definition_8_3_5
abbrev p253_l56 := exp 1
abbrev EulerBase := @p253_l56

theorem theorem_8_3_6_iii (x : ℝ) : exp x ≠ 0 := (exp_pos x).ne'
abbrev ExponentialNeverZero := @theorem_8_3_6_iii

theorem p254_l29 (y : ℝ) : (fun x => exp (x+y)/exp y) = exp := by
  apply theorem_8_3_4
  · intro x; simpa using ((hasDerivAt_id' x).add_const y).exp.div_const (exp y)
  simp [theorem_8_3_6_iii]
abbrev NormalizedShiftedExponential := @p254_l29

theorem theorem_8_3_6_iv (x y : ℝ) : exp (x+y) = exp x*exp y := exp_add x y
abbrev ExponentialAddition := @theorem_8_3_6_iv
theorem theorem_8_3_6_v (r : ℚ) : exp r = EulerBase ^ (r:ℝ) := (exp_one_rpow _).symm
abbrev ExponentialRationalExponent := @theorem_8_3_6_v

theorem p254_l38 (p : 1 ≤ n) (m : ℤ) (x : ℝ) :
    exp (n*x) = exp x^n ∧ exp (1/n)^n = EulerBase ∧ exp (-(n:ℝ)) = 1/EulerBase^n ∧
    exp ((m:ℝ)/n) = exp (1/n)^m := by
  refine ⟨exp_nat_mul x n,?_,?_,?_⟩
  · rw [← exp_nat_mul,mul_one_div,div_self (by positivity)]
  · simp [EulerBase,p253_l56,exp_neg,one_div]
  cases m <;> simp [div_eq_mul_inv,← exp_nat_mul,exp_neg]
  rw [← exp_neg]; congr 1; ring
abbrev ExponentialIntegerRoots := @p254_l38

theorem theorem_8_3_7 : StrictMono exp ∧ Set.range exp = Ioi 0 ∧
    Tendsto exp atBot (𝓝 0) ∧ Tendsto exp atTop atTop :=
  ⟨exp_strictMono,Set.ext fun x => ⟨by rintro ⟨y,rfl⟩; exact exp_pos _,
    fun h => ⟨log x,exp_log h⟩⟩,tendsto_exp_atBot,tendsto_exp_atTop⟩
abbrev ExponentialOrderRangeAndLimits := @theorem_8_3_7

theorem figure_8_3_1 : exp 0 = 1 ∧ 2 < EulerBase ∧ ∀ x, 0 < exp x ∧ exp (-x) = 1/exp x :=
  ⟨exp_zero,exp_one_gt_two,fun x => ⟨exp_pos x,by rw [exp_neg,one_div]⟩⟩
abbrev ExponentialGraphLandmarks := @figure_8_3_1

end
end Bartle.RealAnalysis.Chapter08
