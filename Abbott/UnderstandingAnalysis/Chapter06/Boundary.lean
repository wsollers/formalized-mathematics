import Abbott.UnderstandingAnalysis.Chapter06.Expansions

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
open Real

theorem exercise_6_5_1_a_iff (x : ℝ) :
    (∃ l, Tendsto (fun n => ∑ i ∈ Finset.range n, (-1)^i*x^(i+1)/(i+1:ℝ)) atTop (𝓝 l)) ↔
      x ∈ Ioc (-1:ℝ) 1 := by
  have k (i : ℕ) : (-1)^i*x^(i+1)/(i+1:ℝ) = altH i*x^i*x := by rw [altH,pow_succ]; ring
  simp_rw [k]
  refine ⟨?_,fun h => ⟨_,exercise_6_5_1_a.2.1 h⟩⟩
  rintro ⟨l,t⟩
  by_cases e : x = 0
  · subst x; norm_num
  have s : Tendsto (fun n => partialSum (powers altH) n x) atTop (𝓝 (l/x)) := by
    apply (t.div_const x).congr
    intro n; simp [partialSum,powers,Finset.sum_div,mul_div_cancel_right₀ _ e]
  exact altBoundary s.cauchySeq
abbrev ExactLogInterval := @exercise_6_5_1_a_iff

theorem theorem_P209L012 : Tendsto (fun k => ∑ i ∈ Finset.range k, (-1:ℝ)^i*(-1)^(2*i+1)/(2*i+1))
    atTop (𝓝 (arctan (-1))) := by
  rw [arctan_neg,arctan_one]
  apply theorem_P180L080.neg.congr
  intro n
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ,pow_mul]
  norm_num
  ring
abbrev NegativeArctangentEndpoint := @theorem_P209L012

theorem exercise_6_6_2_c_value (h : |x| ≤ 1) : Tendsto (fun n => ∑ i ∈ Finset.range n, altH i*(x^2)^i*x^2)
    atTop (𝓝 (log (1+x^2))) :=
  exercise_6_5_1_a.2.1 ⟨by nlinarith [sq_nonneg x],by nlinarith [sq_abs x,abs_nonneg x]⟩
abbrev LogarithmSquareValue := @exercise_6_6_2_c_value

noncomputable def cosTerm (n : ℕ) (x : ℝ) := cos (n*x)
noncomputable def cosineSpan := Submodule.span ℝ (range cosTerm)
theorem cosMember (n : ℕ) : cosTerm n ∈ cosineSpan := Submodule.subset_span (mem_range_self n)
theorem cosMul {f : ℝ → ℝ} (h : f ∈ cosineSpan) : f*cos ∈ cosineSpan := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n,rfl⟩ := hf
    have d : cosTerm n*cos = (1/2:ℝ) • (cosTerm (n+1)+cosTerm (if n = 0 then 1 else n-1)) := by
      funext y
      cases n with
      | zero => simp [cosTerm]; ring
      | succ n =>
        simp only [Pi.mul_apply,Pi.smul_apply,Pi.add_apply,cosTerm,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,Nat.cast_succ,
          smul_eq_mul]
        rw [show ((n:ℝ)+1+1)*y = ((n:ℝ)+1)*y+y by ring,
          show (n:ℝ)*y = ((n:ℝ)+1)*y-y by ring,cos_add,cos_sub]; ring
    rw [d]
    exact cosineSpan.smul_mem _ (cosineSpan.add_mem (cosMember _) (cosMember _))
  | zero => rw [zero_mul]; exact cosineSpan.zero_mem
  | add f g _ _ a b => rw [add_mul]; exact cosineSpan.add_mem a b
  | smul t f _ a => rw [smul_mul_assoc]; exact cosineSpan.smul_mem _ a

theorem theorem_P222L029 (p : Polynomial ℝ) : (fun y => p.eval (cos y)) ∈ cosineSpan := by
  induction p using Polynomial.induction_on with
  | C c =>
    convert! cosineSpan.smul_mem c (cosMember 0) using 1
    ext; simp [cosTerm]
  | add p q hp hq =>
    simpa only [Polynomial.eval_add,Pi.add_def] using cosineSpan.add_mem hp hq
  | monomial n a ih =>
    simpa only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,pow_succ,Pi.mul_def,
      mul_assoc] using cosMul ih
abbrev CosinePolynomialSpan := @theorem_P222L029

end Abbott.UnderstandingAnalysis.Chapter06
