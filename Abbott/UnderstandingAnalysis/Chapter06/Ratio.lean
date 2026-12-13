import Abbott.UnderstandingAnalysis.Chapter06.Abel

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
variable {u v : ℕ → ℝ}

theorem ratioControl (p : ∀ n, u n ≠ 0) {w : ℕ → ℝ} (h : Tendsto w atTop (𝓝 a))
    (k : ∀ᶠ n in atTop, |u (n+1)/u n| ≤ w n) (q : a*|x| < 1) : Summable (fun n => u n*x^n) := by
  obtain ⟨s,t,v⟩ := exists_between q
  apply summable_of_ratio_norm_eventually_le v
  filter_upwards [k,(h.mul_const |x|).eventually (gt_mem_nhds t)] with n hn m
  have z := (mul_le_mul_of_nonneg_right hn (abs_nonneg x)).trans m.le
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,pow_succ,abs_mul]
  rw [abs_div,div_mul_eq_mul_div,div_le_iff₀ (abs_pos.mpr (p n))] at z
  convert! mul_le_mul_of_nonneg_right z (abs_nonneg (x^n)) using 1 <;> ring

theorem exercise_6_5_7_a (p : ∀ n, u n ≠ 0) (h : Tendsto (fun n => |u (n+1)/u n|) atTop (𝓝 a))
    (q : |x| < 1/a) : Summable (fun n => u n*x^n) := by
  have ha : 0 < a := one_div_pos.mp ((abs_nonneg _).trans_lt q)
  exact ratioControl p h (Eventually.of_forall fun _ => le_rfl) (by rw [mul_comm]; exact (lt_div_iff₀ ha).mp q)
abbrev RatioRadius := @exercise_6_5_7_a

theorem exercise_6_5_7_b (p : ∀ n, u n ≠ 0) (h : Tendsto (fun n => |u (n+1)/u n|) atTop (𝓝 0))
    (x : ℝ) : Summable (fun n => u n*x^n) :=
  ratioControl p h (Eventually.of_forall fun _ => le_rfl) (by simp)
abbrev ZeroRatio := @exercise_6_5_7_b

theorem exercise_6_5_7_c (p : ∀ n, u n ≠ 0) (s : ℕ → ℝ)
    (m : ∀ n, IsLUB ((fun i => |u (i+1)/u i|) '' Ici n) (s n))
    (h : Tendsto s atTop (𝓝 a)) (q : a = 0 ∨ |x| < 1/a) : Summable (fun n => u n*x^n) := by
  apply ratioControl p h (Eventually.of_forall fun n => (m n).1 ⟨n,le_refl n,rfl⟩)
  rcases q with e|q
  · simp [e]
  rw [mul_comm]
  exact (lt_div_iff₀ (one_div_pos.mp ((abs_nonneg _).trans_lt q))).mp q
abbrev UpperRatio := @exercise_6_5_7_c

theorem exercise_6_5_11_a (h : Tendsto (fun n => ∑ i ∈ Finset.range n, u i) atTop (𝓝 a)) :
    (∀ x ∈ Ico (0:ℝ) 1, Summable (fun n => u n*x^n)) ∧
    Tendsto (fun x => ∑' n, u n*x^n) (𝓝[<] 1) (𝓝 a) := by
  refine ⟨fun y hy => ?_,Real.tendsto_tsum_powerSeries_nhdsWithin_lt h⟩
  exact (theorem_6_5_1 (u := u) (a := 1)
    (by simpa [Converges,partialSum,powers] using h.cauchySeq)
    (by rw [abs_of_nonneg hy.1,abs_one]; exact hy.2 : |y| < |(1:ℝ)|)).of_abs
abbrev AbelSummable := @exercise_6_5_11_a

theorem exercise_6_5_11_b : (∀ x ∈ Ico (0:ℝ) 1, Summable (fun n : ℕ => (-1)^n*x^n)) ∧
    Tendsto (fun x : ℝ => ∑' n : ℕ, (-1)^n*x^n) (𝓝[<] 1) (𝓝 (1/2)) := by
  have aux (y : ℝ) (hy : y ∈ Ico (0:ℝ) 1) : HasSum (fun n : ℕ => (-1)^n*y^n) (1/(1+y)) := by
    simp_rw [← mul_pow,neg_one_mul]; simpa [one_div] using hasSum_geometric_of_abs_lt_one
      (show |-y| < 1 by rw [abs_neg,abs_of_nonneg hy.1]; exact hy.2)
  refine ⟨fun y hy => (aux y hy).summable,?_⟩
  have t : Tendsto (fun x : ℝ => 1/(1+x)) (𝓝[<] 1) (𝓝 (1/(1+1))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)) (by norm_num)
  rw [one_add_one_eq_two] at t
  refine t.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy using (aux y ⟨hy.1.le,hy.2⟩).tsum_eq.symm
abbrev GrandiSum := @exercise_6_5_11_b

end Abbott.UnderstandingAnalysis.Chapter06
