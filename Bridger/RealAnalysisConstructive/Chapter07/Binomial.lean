import Bridger.RealAnalysisConstructive.Chapter07.Taylor

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Filter Set Topology Real Chapter03 Chapter04 Chapter06
variable {a b c x p : ℝ} {n : ℕ}

lemma expJet (k : ℕ) : iteratedDeriv k exp = exp := by
  induction k with
  | zero => simp
  | succ k h => rw [iteratedDeriv_succ,h,Real.deriv_exp]

theorem example_7_4_11 (i : c ∈ Icc a b) :
    (∀ n x, x ∈ Icc a b → |remT exp n c x| ≤ exp b*(b-a)^(n+1)/((n+1).factorial:ℝ)) ∧
    U (fun n => Tpol exp n c) exp (Icc a b) := by
  have E (n) (x) (j : x ∈ Icc a b) :
      |remT exp n c x| ≤ exp b*(b-a)^(n+1)/((n+1).factorial:ℝ) := by
    have H : JetD exp (n+1) (Icc a b) := fun k _ t _ => by
      rw [expJet,expJet]; exact (hasDerivAt_exp _).hasDerivWithinAt
    have K := p274_l36_corrected H ordConnected_Icc i j (m := 0) (M := exp b)
      (fun t l => by rw [expJet]; exact ⟨(exp_pos _).le,exp_le_exp.mpr l.2⟩)
    rw [abs_zero,abs_of_pos (exp_pos _),max_eq_right (exp_pos _).le] at K
    apply K.trans; gcongr; exact abs_le.mpr ⟨by linarith [j.1,i.2],by linarith [i.1,j.2]⟩
  refine ⟨E,?_⟩
  have t := ((tendsto_add_atTop_iff_nat 1).mpr
    (Real.summable_pow_div_factorial (b-a)).tendsto_atTop_zero).const_mul (exp b)
  rw [mul_zero] at t
  apply envelope t
  exact Eventually.of_forall fun n x j => by rw [abs_sub_comm,← mul_div_assoc]; exact E n x j

theorem example_7_4_12_derivative (p : ℝ) (n : ℕ) (h : -1 < x) :
    iteratedDeriv n (fun y => (1+y)^p) x =
      (∏ i ∈ Finset.range n, (p-i))*(1+x)^(p-(n:ℝ)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have t := ((((hasDerivAt_id' x).const_add 1).rpow_const (p := p-(n:ℝ))
      (Or.inl (by linarith))).const_mul (∏ i ∈ Finset.range n, (p-i))).congr_of_eventuallyEq
      ((lt_mem_nhds h).mono fun y j => ih j)
    rw [iteratedDeriv_succ,t.deriv,Finset.prod_range_succ,Nat.cast_succ,← sub_sub]; ring

def binom (p : ℝ) (k : ℕ) := (∏ i ∈ Finset.range k, (p-i))/k.factorial

theorem p274_l77 (p : ℝ) : jet (fun x => (1+x)^p) 0 = binom p := by
  ext k; rw [jet,example_7_4_12_derivative _ _ (by norm_num)]; simp [binom]

theorem p275_l03 {m k : ℕ} (l : m < k) : binom (m:ℝ) k = 0 := by
  rw [binom,Finset.prod_eq_zero (Finset.mem_range.mpr l) (sub_self _),zero_div]

theorem p275_l78 (p : ℝ) (n : ℕ) : ds (binom p) n+n*binom p n = p*binom p n := by
  rw [ds,binom,binom,Finset.prod_range_succ,Nat.factorial_succ]; push_cast; field_simp; ring

lemma binomStep (p x : ℝ) (n : ℕ) :
    terms (binom p) x (n+1) = (p-n)/(n+1:ℝ)*x*terms (binom p) x n := by
  have t := p275_l78 p n
  rw [ds] at t
  unfold terms term; rw [pow_succ]; field_simp; linear_combination x*x^n*t

theorem p275_l10_counterexample :
    (0:ℝ) < 1 ∧ terms (binom 0) 1 1 = 0 ∧
      |terms (binom 0) 1 2| / |terms (binom 0) 1 1| ≠ ((1-0)/(1+1:ℝ))*|1| := by
  norm_num [terms,term,binom,Finset.prod_range_succ]

theorem p275_l09 (p x : ℝ) :
    Lim (fun n : ℕ => |(p-n)/(n+1:ℝ)*x|) |x| ∧
    ∀ n : ℕ, p < n → |terms (binom p) x (n+1)| =
      ((n-p)/(n+1:ℝ))*|x| * |terms (binom p) x n| := by
  constructor
  · have h := ((((p133_l119.1.const_mul (p+1)).sub_const 1).mul_const x).abs)
    simp only [mul_zero,zero_sub,neg_mul,one_mul,abs_neg] at h
    exact h.congr fun n => by congr 2; unfold harm; field_simp; ring
  intro n l
  rw [binomStep,abs_mul,abs_mul,abs_div,abs_of_neg (sub_neg.mpr l),neg_sub,
    abs_of_pos (by positivity : 0 < (n:ℝ)+1)]

theorem p275_l10_corrected (h : p < n) (z : terms (binom p) x n ≠ 0) :
    |terms (binom p) x (n+1)| / |terms (binom p) x n| = ((n-p)/(n+1:ℝ))*|x| := by
  rw [(p275_l09 p x).2 n h,mul_div_cancel_right₀ _ (abs_ne_zero.mpr z)]

lemma binomAbs (p : ℝ) (i : |x| < 1) : Absolute (terms (binom p) x) := by
  obtain ⟨r,l,q⟩ := exists_between i
  apply absolute_iff.mpr
  apply summable_of_ratio_norm_eventually_le q
  filter_upwards [(p275_l09 p x).1.eventually (gt_mem_nhds l)] with n j
  rw [Real.norm_eq_abs,Real.norm_eq_abs,binomStep,abs_mul]
  exact mul_le_mul_of_nonneg_right j.le (abs_nonneg _)

lemma insideBinom (p : ℝ) : Inside (binom p) 1 :=
  fun _ i => ⟨_,ofSum (absolute_iff.mp (binomAbs p i)).hasSum⟩

theorem p275_l27 {B : ℝ → ℝ} (h : Rep (binom p) B (Ioo (-1) 1)) (i : |x| < 1) :
    (1+x)*deriv B x = p*B x := by
  have H := (corollary_7_3_13 one_pos h).1 x (abs_lt.mp i)
  have K := h x (abs_lt.mp i)
  let v := fun k : ℕ => (k:ℝ)*terms (binom p) x k
  have V : SumTo v (x*deriv B x) := by
    rw [proposition_3_3_11_2 v 1]
    have E : tail v 1 = fun n => x * terms (ds (binom p)) x n := by
      ext n; simp [tail,v,terms,term,ds,add_comm 1 n,pow_succ]; ring
    rw [E,show pref v 1 = 0 by simp [pref,v],sub_zero]
    change Tendsto (fun N => ∑ j ∈ Finset.range N, x*terms (ds (binom p)) x j) atTop _
    simpa [SumTo,pref,Finset.mul_sum] using H.const_mul x
  have W := H.add V
  rw [add_mul,one_mul]
  apply tendsto_nhds_unique W
  apply (K.const_mul p).congr; intro n
  unfold pref; rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  unfold v terms term; linear_combination -x^k*p275_l78 p k

theorem example_7_4_12 (p : ℝ) : Rep (binom p) (fun x => (1+x)^p) (Ioo (-1) 1) := by
  obtain ⟨B,h⟩ := makeRep (insideBinom p)
  let F := fun x : ℝ => B x/(1+x)^p
  have A (x) (i : x ∈ Ioo (-1:ℝ) 1) : HasDerivAt F 0 x := by
    obtain ⟨a,u,l⟩ := exists_between i.1
    obtain ⟨b,r,v⟩ := exists_between i.2
    have k := (withinD ((corollary_7_3_13 one_pos h).2 _ _ u v)
      ⟨l.le,r.le⟩).hasDerivAt (Icc_mem_nhds l r)
    have t : 0 < 1+x := by linarith [i.1]
    apply (k.div (((hasDerivAt_id' x).const_add 1).rpow_const (p := p) (Or.inl t.ne'))
      (Real.rpow_pos_of_pos t p).ne').congr_deriv
    rw [Real.rpow_sub_one t.ne']; field_simp
    linear_combination p275_l27 h (abs_lt.mpr i)
  obtain ⟨z,w⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x i => (A x i).differentiableAt.differentiableWithinAt) (fun x i => (A x i).deriv)
  have i : (0:ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
  have t := tendsto_nhds_unique (h _ i) (atZero _)
  have Z : z = 1 := by simpa [F,t,binom] using (w _ i).symm
  intro x j
  have W : B x = (1+x)^p := by
    have P := Real.rpow_pos_of_pos (by linarith [j.1] : 0 < 1+x) p
    simpa using (div_eq_iff P.ne').mp ((w _ j).trans Z)
  try dsimp only
  rw [← W]; exact h x j

theorem p275_l26_counterexample : ¬US (term (binom (-1))) (Ioo (-1) 1) := by
  intro h
  have t := identify h (example_7_4_12 (-1))
  apply example_7_3_15.2.2.2
  have q := theorem_7_1_13 t (fun n => restrictUC
    (compactUC (a := -1) (b := 1) (by unfold sums pref term; fun_prop)) Ioo_subset_Icc_self)
  simpa [pole,Real.rpow_neg_one,one_div] using q

theorem p275_l26_corrected (p : ℝ) (l : 0 ≤ a) (r : a < 1) :
    US (term (binom p)) (Icc (-a) a) ∧ US (mags (term (binom p))) (Icc (-a) a) := by
  obtain ⟨b,u,v⟩ := exists_between r
  exact theorem_7_3_7_1 (insideBinom p b (by rwa [abs_of_pos (l.trans_lt u)]))
    l (u.trans_le (le_abs_self b))

abbrev ExponentialTaylor := @example_7_4_11
abbrev BinomialDerivative := @example_7_4_12_derivative
abbrev GeneralizedBinomial := @binom
abbrev BinomialTaylor := @p274_l77
abbrev TerminatingBinomial := @p275_l03
abbrev BinomialEquation := @p275_l78
abbrev UndefinedBinomialRatio := @p275_l10_counterexample
abbrev BinomialRatio := @p275_l09
abbrev NonzeroBinomialRatio := @p275_l10_corrected
abbrev BinomialDifferentialEquation := @p275_l27
abbrev BinomialIdentification := @example_7_4_12
abbrev NegativeBinomialPole := @p275_l26_counterexample
abbrev CompactBinomial := @p275_l26_corrected

end
end Bridger.RealAnalysisConstructive.Chapter07
