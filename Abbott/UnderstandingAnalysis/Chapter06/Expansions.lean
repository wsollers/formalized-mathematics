import Abbott.UnderstandingAnalysis.Chapter06.Logarithm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
variable {u v : ℕ → ℝ}

open Real

theorem example_6_6_1 (h : |x| < 1) :
    HasSum (fun n : ℕ => (-x^2)^n) (1/(1+x^2)) ∧
    HasSum (fun n : ℕ => (-1)^n*x^(2*n+1)/((2*n+1:ℕ):ℝ)) (arctan x) :=
  ⟨theorem_P180L046 h,theorem_P180L068 h⟩
abbrev ArctangentExpansion := @example_6_6_1

theorem exercise_6_6_1 : Tendsto (fun k => ∑ i ∈ Finset.range k, (-1:ℝ)^i/(2*i+1)) atTop (𝓝 (arctan 1)) ∧
    arctan 1 = π/4 := ⟨by rw [arctan_one]; exact theorem_P180L080,arctan_one⟩
abbrev ArctangentEndpoint := @exercise_6_6_1

theorem exercise_6_6_2_a (x : ℝ) : HasSum (fun n : ℕ => x*((-1)^n*(x^2)^(2*n)/(Nat.factorial (2*n):ℝ)))
    (x*cos (x^2)) := (hasSum_cos _).mul_left x
abbrev CosineSubstitution := @exercise_6_6_2_a

theorem exercise_6_6_2_b : HasSum (fun n : ℕ => x*((n+1:ℝ)*(-(4*x^2))^n)) (x/(1+4*x^2)^2) ↔ |x| < 1/2 := by
  constructor
  · intro h
    by_contra! e
    obtain ⟨n,hn⟩ := (h.summable.tendsto_atTop_zero.abs.eventually
      (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/2))).exists
    simp only [abs_mul,abs_pow,abs_neg,abs_of_pos (by positivity : 0 < (n:ℝ)+1)] at hn
    have k : 1 ≤ |(4:ℝ)| * |x|^2 := by norm_num; nlinarith [sq_abs x]
    exact hn.not_ge (e.trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_mul_of_one_le_of_one_le
      (by simp) (one_le_pow₀ k))))
  · intro h
    have t := theorem_P180L017 (x := -(4*x^2)) (by rw [abs_neg,abs_of_nonneg (by positivity)]; nlinarith [sq_abs x,abs_nonneg x])
    simpa [div_eq_mul_inv] using t.mul_left x
abbrev RationalSubstitution := @exercise_6_6_2_b

theorem exercise_6_6_2_c : (∃ l, Tendsto (fun n => ∑ i ∈ Finset.range n, altH i*(x^2)^i*x^2) atTop (𝓝 l)) ↔
    |x| ≤ 1 := by
  constructor
  · rintro ⟨l,t⟩
    by_cases e : x = 0
    · simp [e]
    have k : Tendsto (fun n => partialSum (powers altH) n (x^2)) atTop (𝓝 (l/x^2)) := by
      apply (t.div_const (x^2)).congr
      intro n; simp [partialSum,powers,Finset.sum_div,mul_div_cancel_right₀ _ (pow_ne_zero 2 e)]
    nlinarith [(altBoundary k.cauchySeq).2,sq_abs x]
  intro h
  exact ⟨_,exercise_6_5_1_a.2.1 ⟨by nlinarith [sq_nonneg x],by nlinarith [sq_abs x,abs_nonneg x]⟩⟩
abbrev LogarithmSubstitution := @exercise_6_6_2_c

noncomputable def expC (n : ℕ) : ℝ := 1/n.factorial
theorem expExpansion (x : ℝ) : HasSum (fun n => expC n*x^n) (exp x) := by
  rw [exp_eq_exp_ℝ]
  apply (NormedSpace.expSeries_div_hasSum_exp x).congr_fun
  intro n; unfold expC; ring

theorem exercise_6_6_5_a (r : ℝ) : coeff exp = expC ∧ UniformSeries (powers expC) exp (Icc (-r) r) := by
  have e : value expC = exp := funext fun x => (expExpansion x).tsum_eq
  refine ⟨(exercise_6_6_3 (by norm_num : (0:ℝ)<1)
    (fun y _ => convergesOfSum (expExpansion y).summable) (fun y _ => congrFun e y)).symm,?_⟩
  rw [← e]
  apply corollary_6_4_5 (Real.summable_pow_div_factorial r)
  intro i y hy
  rw [powers,expC,abs_mul,abs_pow,abs_of_pos (by positivity : 0 < 1/(i.factorial:ℝ)),one_div,
    mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hy) _) (by positivity)
abbrev UniformExponential := @exercise_6_6_5_a

theorem exercise_6_6_5_b (x : ℝ) : HasDerivAt exp (exp x) x := hasDerivAt_exp x
abbrev ExponentialDerivative := @exercise_6_6_5_b

theorem exercise_6_6_5_c (x : ℝ) : HasSum (fun n => expC n*(-x)^n) (exp (-x)) ∧
    value (convolution expC (fun n => expC n*(-1)^n)) x = 1 := by
  have h : HasSum (fun n => expC n*(-1)^n*x^n) (exp (-x)) := by
    simpa only [mul_assoc,← mul_pow,neg_one_mul] using expExpansion (-x)
  refine ⟨expExpansion _,?_⟩
  rw [← multiplySeries (expExpansion x).summable h.summable,value,value,(expExpansion x).tsum_eq,
    h.tsum_eq,← exp_add,add_neg_cancel,exp_zero]
abbrev ExponentialProduct := @exercise_6_6_5_c

end Abbott.UnderstandingAnalysis.Chapter06
