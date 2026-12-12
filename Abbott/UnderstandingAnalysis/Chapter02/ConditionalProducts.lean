import Abbott.UnderstandingAnalysis.Chapter02.MertensProduct
import Abbott.UnderstandingAnalysis.Chapter02.ConditionalParts

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem AlternatingRootSeriesConditional :
    ConditionallyConvergentSeries (AlternatingTerm (fun n : ℕ+ => 1/Real.sqrt (n:ℝ))) := by
  refine ⟨AlternatingRootReciprocalConverges,fun h => ?_⟩
  have hh := theorem_2_7_6 _ (exercise_2_7_8_a _ h)
  have he : (fun n => (AlternatingTerm (fun k : ℕ+ => 1/Real.sqrt (k:ℝ)) n)^2)=
      fun n : ℕ+ => 1/(n:ℝ) := funext AlternatingRootReciprocalSquare
  rw [he] at hh
  exact example_2_4_5 hh

noncomputable def RootAlternatingTerm (n : ℕ+) : ℝ := (-1:ℝ)^(n:ℕ)/Real.sqrt (n:ℝ)

theorem RootAlternatingConditional : ConditionallyConvergentSeries RootAlternatingTerm := by
  have he : RootAlternatingTerm=fun n => -AlternatingTerm (fun k : ℕ+ => 1/Real.sqrt (k:ℝ)) n := by
    funext n
    simp [RootAlternatingTerm,AlternatingTerm,pow_succ,div_eq_mul_inv]
  rw [he]
  exact NegatedConditionalSeries _ AlternatingRootSeriesConditional

theorem RootProductTermFormula (n : ℕ) :
    CauchyProduct RootAlternatingTerm RootAlternatingTerm n=
      (-1:ℝ)^n*(∑ k ∈ Finset.range (n+1),1/(Real.sqrt (k+1:ℝ)*Real.sqrt (n-k+1:ℕ))) := by
  rw [CauchyProductTermFormula,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k≤n := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hk
  simp only [RootAlternatingTerm,Nat.succPNat_coe,Nat.cast_succ]
  rw [div_mul_div_comm,← pow_add]
  have he : k+1+(n-k+1)=n+2 := by omega
  rw [he,pow_add]
  norm_num
  ring

theorem RootProductTermMagnitude (n : ℕ) :
    1≤|CauchyProduct RootAlternatingTerm RootAlternatingTerm n| := by
  rw [RootProductTermFormula,abs_mul,abs_pow]
  norm_num
  rw [abs_of_nonneg (Finset.sum_nonneg (fun k _ => by positivity))]
  have hbound (k : ℕ) (hk : k∈Finset.range (n+1)) :
      1/(n+1:ℝ)≤1/(Real.sqrt (k+1:ℝ)*Real.sqrt (n-k+1:ℕ)) := by
    have hk' : k≤n := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hk
    have hi : Real.sqrt (k+1:ℝ)≤Real.sqrt (n+1:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hk' 1)
    have hj : Real.sqrt (n-k+1:ℕ)≤Real.sqrt (n+1:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (show n-k+1≤n+1 by omega))
    have hp : Real.sqrt (k+1:ℝ)*Real.sqrt (n-k+1:ℕ)≤(n+1:ℝ) := by
      calc
        _ ≤ Real.sqrt (n+1:ℝ)*Real.sqrt (n+1:ℝ) := mul_le_mul hi hj (by positivity) (by positivity)
        _ = _ := Real.mul_self_sqrt (by positivity)
    exact one_div_le_one_div_of_le (by positivity) hp
  have hh := Finset.sum_le_sum hbound
  have he : (∑ _k ∈ Finset.range (n+1),1/(n+1:ℝ))=1 := by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  rw [he] at hh
  simpa only [Nat.cast_add,Nat.cast_one,one_div,mul_inv_rev] using hh

theorem theorem_P096L015 : ConditionallyConvergentSeries RootAlternatingTerm ∧
    ¬ ∃ L,Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      CauchyProduct RootAlternatingTerm RootAlternatingTerm k) atTop (𝓝 L) := by
  refine ⟨RootAlternatingConditional,?_⟩
  rintro ⟨L,hL⟩
  have ht := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  have h0 : Tendsto (CauchyProduct RootAlternatingTerm RootAlternatingTerm) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Finset.sum_range_succ,add_sub_cancel_left,sub_self] using ht
  have he := (Metric.tendsto_nhds.1 h0) 1 (by norm_num)
  obtain ⟨n,hn⟩ := he.exists
  rw [Real.dist_eq,sub_zero] at hn
  exact (not_lt_of_ge (RootProductTermMagnitude n)) hn
abbrev ConditionalRootReciprocalSquareProductDiverges := theorem_P096L015

end Abbott.UnderstandingAnalysis.Chapter02
