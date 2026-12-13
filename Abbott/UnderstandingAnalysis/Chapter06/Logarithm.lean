import Abbott.UnderstandingAnalysis.Chapter06.Coefficients
import Abbott.UnderstandingAnalysis.Chapter06.SeriesExamples

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
variable {u v : ℕ → ℝ}

open Real
noncomputable def altH (n : ℕ) : ℝ := (-1)^n/(n+1:ℝ)
theorem harmonicFailure : ¬ Summable (fun n : ℕ => 1/(n+1:ℝ)) := by
  simpa using (mt (summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)) 1).mp Real.not_summable_one_div_natCast)
theorem logInterior (h : |x| < 1) : HasSum (fun n => altH n*x^n*x) (log (1+x)) := by
  have k := (hasSum_pow_div_log_of_abs_lt_one (x := -x) (by rwa [abs_neg])).neg
  rw [sub_neg_eq_add,neg_neg] at k
  apply k.congr_fun
  intro n
  rw [pow_succ (-x),neg_pow,altH]; ring

theorem exercise_6_6_4 : Tendsto (fun n => ∑ i ∈ Finset.range n, altH i) atTop (𝓝 (log 2)) := by
  have a : Antitone (fun n : ℕ => 1/((n:ℝ)+1)) :=
    fun i j h => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
  obtain ⟨l,t⟩ := a.tendsto_alternating_series_of_tendsto_zero tendsto_one_div_add_atTop_nhds_zero_nat
  have s : Tendsto (fun n => ∑ i ∈ Finset.range n, altH i) atTop (𝓝 l) := by
    simpa [altH,div_eq_mul_inv] using t
  have q := (exercise_6_5_11_a (u := altH) s).2.mul
    (show Tendsto (fun y : ℝ => y) (𝓝[<] 1) (𝓝 1) from nhdsWithin_le_nhds)
  rw [mul_one] at q
  have z : Tendsto (fun y : ℝ => log (1+y)) (𝓝[<] 1) (𝓝 l) := by
    apply q.congr'
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<1)] with y hy
    exact (tsum_mul_right.symm.trans (logInterior (abs_lt.mpr hy)).tsum_eq)
  have e := tendsto_nhds_unique z (((continuousAt_const.add continuousAt_id).log
    (by norm_num : (1:ℝ)+1 ≠ 0)).tendsto.mono_left nhdsWithin_le_nhds)
  norm_num at e
  rwa [← e]
abbrev AlternatingHarmonic := @exercise_6_6_4

theorem altAbs (n : ℕ) : |altH n| = 1/(n+1:ℝ) := by
  simp [altH,abs_div,abs_pow,abs_of_pos (show 0 < (n:ℝ)+1 by positivity)]
theorem altBoundary (h : Converges altH x) : x ∈ Ioc (-1:ℝ) 1 := by
  have b : |x| ≤ 1 := by
    by_contra! e
    apply harmonicFailure
    simpa [altAbs] using theorem_6_5_1 h (by rwa [abs_one] : |(1:ℝ)| < |x|)
  refine ⟨lt_of_le_of_ne (abs_le.mp b).1 ?_,(abs_le.mp b).2⟩
  rintro rfl
  have eq (i : ℕ) : altH i*(-1)^i = 1/(i+1:ℝ) := by
    rw [altH,div_mul_eq_mul_div,← mul_pow]; norm_num
  obtain ⟨l,t⟩ := cauchySeq_tendsto_of_complete h
  simp only [partialSum,powers,eq] at t
  exact harmonicFailure ((summable_iff_not_tendsto_nat_atTop_of_nonneg (fun n => by positivity)).mpr
    (not_tendsto_atTop_of_tendsto_nhds t))

theorem exercise_6_5_1_a : (Converges altH x ↔ x ∈ Ioc (-1:ℝ) 1) ∧
    (x ∈ Ioc (-1:ℝ) 1 → Tendsto (fun n => ∑ i ∈ Finset.range n, altH i*x^i*x)
      atTop (𝓝 (log (1+x)))) ∧ ContinuousOn (fun y : ℝ => log (1+y)) (Ioc (-1) 1) := by
  have t (h : x ∈ Ioc (-1:ℝ) 1) : Tendsto (fun n => ∑ i ∈ Finset.range n, altH i*x^i*x)
      atTop (𝓝 (log (1+x))) := by
    rcases h.2.eq_or_lt with e|e
    · subst x; simpa [one_add_one_eq_two] using exercise_6_6_4
    exact (logInterior (abs_lt.mpr ⟨h.1,e⟩)).tendsto_sum_nat
  refine ⟨⟨altBoundary,fun h => ?_⟩,t,(continuous_const.add continuous_id).continuousOn.log
    (fun y hy => by change 1+y ≠ 0; linarith [hy.1])⟩
  by_cases e : x = 0
  · subst x; exact convergesOfSum (summable_of_ne_finset_zero (s := {0}) (by simp_all))
  have s := (t h).div_const x
  suffices Tendsto (fun n => partialSum (powers altH) n x) atTop (𝓝 (log (1+x)/x)) from this.cauchySeq
  apply s.congr
  intro n; simp [partialSum,powers,Finset.sum_div,mul_div_cancel_right₀ _ e]
abbrev LogarithmDomain := @exercise_6_5_1_a

theorem exercise_6_5_1_b (h : x ∈ Ioc (-1:ℝ) 1) :
    HasDerivWithinAt (fun y : ℝ => log (1+y)) (1/(1+x)) (Ioc (-1) 1) x := by
  simpa using (((hasDerivAt_id' x).const_add 1).log (by linarith [h.1])).hasDerivWithinAt (s := Ioc (-1) 1)
abbrev LogarithmDerivative := @exercise_6_5_1_b

end Abbott.UnderstandingAnalysis.Chapter06
