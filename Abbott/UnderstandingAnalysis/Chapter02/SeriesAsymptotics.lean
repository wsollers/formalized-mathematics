import Abbott.UnderstandingAnalysis.Chapter02.SeriesAlgebra

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem exercise_2_7_7_a (a : ℕ+ → ℝ) (ha : ∀ n,0 < a n) (L : ℝ) (hL : L ≠ 0)
    (h : Tendsto (fun n : ℕ+ => (n:ℝ)*a n) atTop (𝓝 L)) : ¬ ConvergentSeries a := by
  have hnon : 0 ≤ L := ge_of_tendsto h (Eventually.of_forall (fun n => mul_nonneg (by positivity) (ha n).le))
  have hp : 0 < L := lt_of_le_of_ne hnon (Ne.symm hL)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds (by linarith : L/2<L)))
  intro hc
  apply ScaledHarmonicDivergent (L/2) (by positivity)
  apply theorem_P085L014 _ a N (fun n _ => by positivity) _ hc
  intro n hn
  apply (div_le_iff₀ (by positivity : (0:ℝ)<(n:ℝ))).2
  have hh := hN n hn
  nlinarith
abbrev NonzeroLimitOfIndexTimesPositiveTermsForcesDivergence := exercise_2_7_7_a

theorem WeightedSquareBoundAbsolute (a : ℕ+ → ℝ)
    (h : BoundedSequence (fun n : ℕ+ => (n:ℝ)^2*a n)) : AbsolutelyConvergentSeries a := by
  obtain ⟨M,hM,hbound⟩ := (definition_2_3_1 _).1 h
  apply theorem_2_7_4_i _ (fun n : ℕ+ => M*(1/(n:ℝ)^2)) (fun n => abs_nonneg _)
  · intro n
    have hh := hbound n
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<(n:ℝ)^2)] at hh
    rw [mul_one_div]
    apply (le_div_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^2)).2
    nlinarith
  · obtain ⟨L,_,hL⟩ := example_2_4_4
    exact ConvergentSeriesScale _ M ⟨L,hL⟩

theorem exercise_2_7_7_b (a : ℕ+ → ℝ) (ha : ∀ n,0 < a n) (L : ℝ)
    (h : Tendsto (fun n : ℕ+ => (n:ℝ)^2*a n) atTop (𝓝 L)) : ConvergentSeries a :=
  theorem_2_7_6 a (WeightedSquareBoundAbsolute a (theorem_2_3_2 _ L h))
abbrev FiniteLimitOfSquaredIndexTimesTermsEnsuresConvergence := exercise_2_7_7_b

theorem exercise_2_7_8_c (a : ℕ+ → ℝ) (ha : ConditionallyConvergentSeries a) :
    ¬ ConvergentSeries (fun n : ℕ+ => (n:ℝ)^2*a n) := by
  intro h
  exact ha.2 (WeightedSquareBoundAbsolute a
    (theorem_2_3_2 _ 0 (theorem_2_7_3 _ h)))
abbrev SquaredIndexWeightDestroysConditionalSeriesConvergence := exercise_2_7_8_c

theorem exercise_2_7_9_a (a : ℕ+ → ℝ) (ha : ∀ n,a n ≠ 0) (r r' : ℝ)
    (hr : r < r') (hr' : r' < 1) (h : Tendsto (fun n => |a (n+1)/a n|) atTop (𝓝 r)) :
    ∃ N : ℕ+, ∀ n ≥ N, |a (n+1)| ≤ |a n| * r' := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually_le_const hr)
  refine ⟨N,fun n hn => ?_⟩
  have hh := hN n hn
  rw [abs_div] at hh
  have hp : 0 < |a n| := abs_pos.mpr (ha n)
  have ht := (div_le_iff₀ hp).1 hh
  nlinarith
abbrev RatioLimitGivesEventualGeometricBound := exercise_2_7_9_a

theorem exercise_2_7_9_b (a : ℕ+ → ℝ) (N : ℕ+) (r r' : ℝ) (hr : 0 ≤ r)
    (hrr : r < r') (hr' : r' < 1) :
    ∃ L, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,|a N| * r'^k) atTop (𝓝 L) := by
  have habs : |r'| < 1 := by rw [abs_of_pos (hr.trans_lt hrr)]; exact hr'
  exact ⟨_,((hasSum_geometric_of_abs_lt_one habs).mul_left |a N|).tendsto_sum_nat⟩
abbrev RatioComparisonGeometricSeriesConverges := exercise_2_7_9_b

theorem exercise_2_7_9_c (a : ℕ+ → ℝ) (ha : ∀ n,a n ≠ 0) (r : ℝ) (hr : r < 1)
    (h : Tendsto (fun n => |a (n+1)/a n|) atTop (𝓝 r)) :
    AbsolutelyConvergentSeries a ∧ ConvergentSeries a := by
  have hn : Tendsto (fun n : ℕ => ‖a (n+1).succPNat‖/‖a n.succPNat‖) atTop (𝓝 r) := by
    have ht := h.comp OrderIso.pnatIsoNat.symm.tendsto_atTop
    have he : (fun n : ℕ => |a (OrderIso.pnatIsoNat.symm n+1)/a (OrderIso.pnatIsoNat.symm n)|)=
        fun n : ℕ => ‖a (n+1).succPNat‖/‖a n.succPNat‖ := by
      funext n
      have hs : n.succPNat+1=(n+1).succPNat := Subtype.ext (by change n+1+1=(n+1)+1; rfl)
      simp only [OrderIso.pnatIsoNat_symm_apply,hs,abs_div,Real.norm_eq_abs]
    change Tendsto (fun n : ℕ => |a (OrderIso.pnatIsoNat.symm n+1)/a (OrderIso.pnatIsoNat.symm n)|) atTop (𝓝 r) at ht
    rw [he] at ht
    exact ht
  have hs : Summable (fun n : ℕ => a n.succPNat) := summable_of_ratio_test_tendsto_lt_one hr
    (Eventually.of_forall (fun n => ha n.succPNat)) hn
  have hs' : Summable a := (Equiv.summable_iff (f := a) Equiv.pnatEquivNat.symm).1 hs
  exact ⟨(AbsoluteConvergenceIffSummable a).2 hs',SummableConvergentSeries a hs'⟩
abbrev RatioTestGivesAbsoluteConvergence := exercise_2_7_9_c

theorem exercise_2_7_5 (p : ℝ) : ConvergentSeries (fun n : ℕ+ => 1/(n:ℝ)^p) ↔ 1 < p :=
  corollary_2_4_7 p
abbrev ReciprocalPowerSeriesConvergenceCriterion := exercise_2_7_5

end Abbott.UnderstandingAnalysis.Chapter02
