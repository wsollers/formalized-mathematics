import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.SeriesOperations
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology
noncomputable def example_3_49_terms (n : ℕ) : ℝ := (-1)^n/Real.sqrt ((n:ℝ)+1)
noncomputable abbrev AlternatingReciprocalSquareRootTerms := @example_3_49_terms

theorem example_3_49_conditional : remarks_3_46_conditional example_3_49_terms := by
  have ht : Tendsto (fun n : ℕ => 1/Real.sqrt ((n:ℝ)+1)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)+1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp h
  have hm : Antitone (fun n : ℕ => 1/Real.sqrt ((n:ℝ)+1)) := by
    intro i j hij
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity))
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hij 1))
  constructor
  · apply (helper_series_cauchy_iff _).mpr
    simpa only [example_3_49_terms,div_eq_mul_inv,one_mul] using
      hm.cauchySeq_alternating_series_of_tendsto_zero ht
  · intro h
    have he (n : ℕ) : ‖example_3_49_terms n‖=1/((n:ℝ)+1)^((1:ℝ)/2) := by
      simp [example_3_49_terms,norm_div,norm_pow,Real.norm_eq_abs,Real.sqrt_eq_rpow,
        abs_of_nonneg (Real.rpow_nonneg (show (0:ℝ) ≤ n+1 by positivity) _)]
    have hh : definition_3_21_converges (fun n : ℕ => 1/((n:ℝ)+1)^((1:ℝ)/2)) := by
      simpa only [absolute_convergence,he] using h
    have := (theorem_3_28 ((1:ℝ)/2)).mp hh
    norm_num at this
abbrev AlternatingSquareRootSeriesIsConditional := @example_3_49_conditional

theorem example_3_49_product_formula (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), example_3_49_terms k * example_3_49_terms (n-k)) =
    (-1:ℝ)^n * ∑ k ∈ Finset.range (n+1),
      1/Real.sqrt (((n-k:ℕ):ℝ)+1)/Real.sqrt ((k:ℝ)+1) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
  dsimp [example_3_49_terms]
  rw [div_mul_div_comm,← pow_add,Nat.add_sub_of_le hk']
  ring
abbrev SquareRootCauchyProductSignFormula := @example_3_49_product_formula

theorem example_3_49_product_bound (n : ℕ) :
    2*((n:ℝ)+1)/((n:ℝ)+2) ≤
      ‖∑ k ∈ Finset.range (n+1), example_3_49_terms k * example_3_49_terms (n-k)‖ := by
  rw [example_3_49_product_formula,norm_mul,norm_pow]
  norm_num only [norm_neg,norm_one,one_pow,one_mul]
  have hs : 0 ≤ ∑ k ∈ Finset.range (n+1), 1/Real.sqrt (((n-k:ℕ):ℝ)+1)/Real.sqrt ((k:ℝ)+1) := by
    apply Finset.sum_nonneg
    intro k hk
    positivity
  rw [Real.norm_eq_abs,abs_of_nonneg hs]
  calc
    _ = ∑ k ∈ Finset.range (n+1), (2:ℝ)/(n+2) := by simp [Finset.sum_const]; ring
    _ ≤ _ := Finset.sum_le_sum (fun k hk => helper_cauchy_sqrt_bound n k (by have := Finset.mem_range.mp hk; omega))
abbrev SquareRootCauchyProductTermsBoundedAwayFromZero := @example_3_49_product_bound


theorem example_3_49_divergent : definition_3_21_diverges
    (fun n => ∑ k ∈ Finset.range (n+1), example_3_49_terms k*example_3_49_terms (n-k)) := by
  intro h
  have ht := ((helper_limit_iff _ _).mp (theorem_3_23_terms _ h)).norm
  have he := ht.eventually (gt_mem_nhds (show ‖(0:ℝ)‖ < 1 by norm_num))
  obtain ⟨n,hn⟩ := he.exists
  have hb := example_3_49_product_bound n
  have hl : (1:ℝ) ≤ 2*((n:ℝ)+1)/((n:ℝ)+2) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  linarith
abbrev ConditionalCauchySquareDiverges := @example_3_49_divergent

theorem example_3_49 : remarks_3_46_conditional example_3_49_terms ∧
    definition_3_21_diverges (fun n => ∑ k ∈ Finset.range (n+1),
      example_3_49_terms k*example_3_49_terms (n-k)) :=
  ⟨example_3_49_conditional,example_3_49_divergent⟩
abbrev CauchyProductOfConditionalSeriesCanDiverge := @example_3_49

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
