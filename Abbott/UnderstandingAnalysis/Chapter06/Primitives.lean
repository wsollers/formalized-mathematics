import Abbott.UnderstandingAnalysis.Chapter06.Power

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
variable {u v : ℕ → ℝ}

open Chapter05

theorem theorem_6_5_7_continuity (h : Pointwise (partialSum (powers u)) F A) : ContinuousOn F A := by
  rw [continuousOn_iff_continuous_restrict,continuous_iff_continuousAt]
  intro y
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro z hz
  let w := fun n => (z n : ℝ)
  have t : Tendsto w atTop (𝓝 (y:ℝ)) := continuous_subtype_val.continuousAt.tendsto.comp hz
  let B := insert (y:ℝ) (range w)
  have s : B ⊆ A := insert_subset y.property (range_subset_iff.mpr fun n => (z n).property)
  obtain ⟨G,k⟩ := theorem_6_5_5 t.isCompact_insert_range (u := u) (fun x hx => (h x (s hx)).cauchySeq)
  have c : ContinuousOn G B := theorem_6_4_2 (f := powers u)
    (fun i => (continuous_const.mul (continuous_id.pow i)).continuousOn) k
  have e : EqOn F G B := fun x hx => tendsto_nhds_unique (h x (s hx)) (TendstoUniformlyOn.tendsto_at k hx)
  have v : Tendsto w atTop (𝓝[B] (y:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨t,Eventually.of_forall fun n => Or.inr (mem_range_self n)⟩
  exact ((c.congr e _ (mem_insert _ _)).tendsto.comp v)
abbrev PowerContinuity := @theorem_6_5_7_continuity

noncomputable def primitive (u : ℕ → ℝ) (x : ℝ) := ∑' n : ℕ, u n/(n+1:ℝ)*x^(n+1)

theorem exercise_6_5_4_a (h : Inside u r) (p : |x| < r) :
    Summable (fun n : ℕ => u n/(n+1:ℝ)*x^(n+1)) ∧ HasDerivAt (primitive u) (value u x) x := by
  constructor
  · apply ((innerSum h p).norm.mul_right |x|).of_norm_bounded
    intro n
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_div,abs_of_pos
      (by positivity : (0:ℝ)<n+1),pow_succ,abs_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_self (abs_nonneg _) (by simp)) (abs_nonneg _)) (abs_nonneg _)
  obtain ⟨t,ht,k⟩ := exists_between p
  have q := (abs_nonneg _).trans_lt ht
  apply hasDerivAt_tsum_of_isPreconnected (g := fun n : ℕ => fun y => u n/(n+1:ℝ)*y^(n+1))
    (g' := powers u) (t := Ioo (-t) t) (innerSum h (x := t) (by rwa [abs_of_pos q])).abs
    isOpen_Ioo isPreconnected_Ioo _ _ (show (0:ℝ) ∈ Ioo (-t) t from ⟨neg_neg_of_pos q,q⟩)
    (by simp) (abs_lt.mp ht)
  · intro n y _
    convert! (hasDerivAt_pow (n+1) y).const_mul (u n/(n+1:ℝ)) using 1
    rw [powers,Nat.cast_succ,Nat.add_sub_cancel]; field_simp
  intro n y hy
  rw [Real.norm_eq_abs,powers,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos q]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hy).le _) (abs_nonneg _)
abbrev PowerPrimitive := @exercise_6_5_4_a

theorem exercise_6_5_4_b (h : Inside u r) (d : ∀ x ∈ Ioo (-r) r, HasDerivAt F (value u x) x) :
    ∃ c, ∀ x ∈ Ioo (-r) r, F x = primitive u x+c :=
  corollary_5_3_4 (D := value u) (fun y hy => (d y hy).hasDerivWithinAt)
    (fun _ hy => (exercise_6_5_4_a h (abs_lt.mpr hy)).2.hasDerivWithinAt)
abbrev AllPrimitives := @exercise_6_5_4_b

theorem exercise_6_5_6 : (∑' n : ℕ, n/(2:ℝ)^n) = 2 ∧ (∑' n : ℕ, (n:ℝ)^2/2^n) = 6 := by
  have h : ‖(1/2:ℝ)‖ < 1 := by norm_num
  have a := hasSum_coe_mul_geometric_of_norm_lt_one h
  have b := summable_pow_mul_geometric_of_norm_lt_one 2 h
  let S := ∑' n : ℕ, (n:ℝ)^2*(1/2:ℝ)^n
  have e : S = (S+2*∑' n : ℕ, (n:ℝ)*(1/2:ℝ)^n + 2)/2 := by
    have q := b.tsum_eq_zero_add
    change S = _ at q
    conv_lhs => rw [q]
    unfold S
    simp only [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add]
    conv_rhs => lhs; rhs; rw [← hasSum_geometric_two.tsum_eq]
    rw [← tsum_mul_left,← b.tsum_add (a.summable.mul_left 2),
      ← (b.add (a.summable.mul_left 2)).tsum_add hasSum_geometric_two.summable,← tsum_div_const]
    apply tsum_congr
    intro n; rw [Nat.cast_succ,pow_succ (1/2:ℝ)]; ring
  have p : (∑' n : ℕ, (n:ℝ)*(1/2:ℝ)^n) = 2 := by rw [a.tsum_eq]; norm_num
  have k : S = 6 := by linarith
  unfold S at k
  simpa only [div_eq_mul_inv,one_mul,inv_pow] using And.intro p k
abbrev GeometricMoments := @exercise_6_5_6

end Abbott.UnderstandingAnalysis.Chapter06
