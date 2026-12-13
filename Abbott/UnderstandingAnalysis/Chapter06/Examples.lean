import Abbott.UnderstandingAnalysis.Chapter06.Uniform

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
noncomputable def parabola (n : ℕ) (x : ℝ) := (x^2+n*x)/n
noncomputable def spike (x : ℝ) := if x = 1 then (1:ℝ) else 0
theorem parabolaError (n : ℕ) (hn : 0 < n) (x : ℝ) : parabola n x-x = x^2/n := by
  unfold parabola; field_simp; ring

theorem example_6_2_2_i : Pointwise parabola id univ := by
  intro x _
  have t := (overNat (x^2)).add_const x
  rw [zero_add] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn using (sub_eq_iff_eq_add.mp (parabolaError n hn x)).symm
abbrev ParabolaLimit := @example_6_2_2_i

theorem example_6_2_2_ii : Pointwise (fun n x => x^n) spike (Icc 0 1) := by
  intro x hx
  rcases hx.2.eq_or_lt with e|p
  · simp [e,spike]
  simpa [spike,p.ne] using tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 p
abbrev PowerLimit := @example_6_2_2_ii

theorem example_6_2_2_iii (x : ℝ) : Tendsto (fun n : ℕ => |x|^(1+1/(2*(n:ℝ)+1):ℝ)) atTop (𝓝 |x|) := by
  have t : Tendsto (fun n : ℕ => 1/(2*(n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2)))
  simpa using (tendsto_const_nhds (x := |x|)).rpow (t.const_add 1) (Or.inr (by norm_num))
abbrev OddRootLimit := @example_6_2_2_iii

theorem theorem_P185L017 : ¬ ContinuousWithinAt spike (Icc 0 1) 1 := by
  intro h
  have t := h.tendsto.mono_left (show 𝓝[<] (1:ℝ) ≤ 𝓝[Icc 0 1] 1 from
    nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))
  have e : spike 1 = 0 := tendsto_nhds_unique t (tendsto_const_nhds.congr'
    (eventually_mem_nhdsWithin.mono fun y hy => by simp [spike,(show y < 1 from hy).ne]))
  simp [spike] at e
abbrev DiscontinuousPowerLimit := @theorem_P185L017

theorem theorem_P186L048 (n : ℕ) : ((1/2:ℝ)^n < 1/3 ↔ 2 ≤ n) ∧ ((9/10:ℝ)^n < 1/3 ↔ 11 ≤ n) := by
  constructor
  · constructor
    · intro h; by_contra! p; interval_cases n <;> norm_num at h
    exact fun p => lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) p) (by norm_num)
  constructor
  · intro h; by_contra! p
    have := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num) (show n ≤ 10 by omega)
    norm_num at this; linarith
  exact fun p => lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) p) (by norm_num)
abbrev PowerThresholds := @theorem_P186L048

theorem example_6_2_4_i : TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => 1/(n*(1+x^2))) (fun _ => 0) atTop univ := by
  apply byMajorant (overNat 1)
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro y _
  rw [sub_zero,abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) (by nlinarith))
abbrev UniformReciprocal := @example_6_2_4_i

theorem example_6_2_4_ii : ¬ TendstoUniformlyOn parabola id atTop univ := by
  intro h
  obtain ⟨N,k⟩ := definition_6_2_3.mp h 1 zero_lt_one
  have t := k (N+1) (by omega) (N+1) trivial
  rw [id_eq,parabolaError _ (by omega),abs_of_pos (by positivity),div_lt_iff₀ (by positivity)] at t
  push_cast at t; nlinarith
abbrev ParabolaNonuniform := @example_6_2_4_ii

theorem theorem_P188L007 (b : ℝ) : TendstoUniformlyOn parabola id atTop (Icc (-b) b) := by
  apply byMajorant (overNat (b^2))
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro y hy
  rw [id_eq,parabolaError _ hn,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (by nlinarith [hy.1,hy.2]) (by positivity)
abbrev BoundedParabola := @theorem_P188L007

theorem exercise_6_2_14_b : (∀ n : ℕ, UniformContinuousOn (fun x : ℝ => x^n) (Icc 0 1)) ∧
    ¬ TendstoUniformlyOn (fun n x => x^n) spike atTop (Icc 0 1) :=
  ⟨fun n => isCompact_Icc.uniformContinuousOn_of_continuous (continuous_id.pow n).continuousOn,
    fun h => theorem_P185L017 (theorem_6_2_6 h (by norm_num)
      (Eventually.of_forall fun n => (continuous_id.pow n).continuousWithinAt))⟩
abbrev PowersNotUniform := @exercise_6_2_14_b

end Abbott.UnderstandingAnalysis.Chapter06
