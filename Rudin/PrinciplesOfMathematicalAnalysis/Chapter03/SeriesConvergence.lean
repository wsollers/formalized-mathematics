import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.UpperLowerLimits
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology
variable {E : Type*} [NormedAddCommGroup E]
def definition_3_21 (a : ℕ → E) (s : E) : Prop :=
  definition_3_1 (fun n => ∑ i ∈ Finset.range n, a i) s
abbrev SeriesAsLimitsOfOrderedPartialSums := @definition_3_21

def definition_3_21_converges (a : ℕ → E) : Prop := ∃ s, definition_3_21 a s
abbrev OrderedSeriesConverges := @definition_3_21_converges

def definition_3_21_diverges (a : ℕ → E) : Prop := ¬ definition_3_21_converges a
abbrev OrderedSeriesDiverges := @definition_3_21_diverges

theorem helper_series_limit_iff (a : ℕ → E) (s : E) :
    definition_3_21 a s ↔ Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop (𝓝 s) :=
  helper_limit_iff _ _
abbrev OrderedSeriesLimitBridge := @helper_series_limit_iff

theorem helper_series_conditional_iff (a : ℕ → E) (s : E) :
    definition_3_21 a s ↔ HasSum a s (SummationFilter.conditional ℕ) := by
  rw [helper_series_limit_iff]
  change _ ↔ Tendsto (fun t : Finset ℕ => ∑ i ∈ t, a i) _ _
  rw [SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  rfl
abbrev OrderedSeriesConditionalSummationBridge := @helper_series_conditional_iff

theorem definition_3_21_recover (s : ℕ → E) (n : ℕ) :
    s 0 + ∑ i ∈ Finset.range n, (s (i+1)-s i) = s n := by
  rw [Finset.sum_range_sub]
  abel
abbrev EverySequenceIsItsDifferenceSeries := @definition_3_21_recover

theorem helper_series_cauchy_iff [CompleteSpace E] (a : ℕ → E) :
    definition_3_21_converges a ↔ CauchySeq (fun n => ∑ i ∈ Finset.range n, a i) := by
  constructor
  · rintro ⟨s,hs⟩
    exact ((helper_series_limit_iff _ _).mp hs).cauchySeq
  · intro h
    obtain ⟨s,hs⟩ := cauchySeq_tendsto_of_complete h
    exact ⟨s,(helper_series_limit_iff _ _).mpr hs⟩
abbrev OrderedSeriesCauchyBridge := @helper_series_cauchy_iff

theorem theorem_3_22 [CompleteSpace E] (a : ℕ → E) :
    definition_3_21_converges a ↔
      ∀ ε > (0:ℝ), ∃ N, ∀ n m : ℕ, N ≤ n → n ≤ m → ‖∑ i ∈ Finset.Ico n m, a i‖ ≤ ε := by
  rw [helper_series_cauchy_iff,Metric.cauchySeq_iff]
  constructor
  · intro h ε hε
    obtain ⟨N,hN⟩ := h ε hε
    refine ⟨N,fun n m hn hnm => ?_⟩
    have h := hN m (hn.trans hnm) n hn
    rw [dist_eq_norm,← Finset.sum_Ico_eq_sub _ hnm] at h
    exact h.le
  · intro h ε hε
    obtain ⟨N,hN⟩ := h (ε/2) (by positivity)
    refine ⟨N,fun n hn m hm => ?_⟩
    rcases le_total m n with hmn | hnm
    · rw [dist_eq_norm,← Finset.sum_Ico_eq_sub _ hmn]
      exact (hN m n hm hmn).trans_lt (by linarith)
    · rw [dist_comm,dist_eq_norm,← Finset.sum_Ico_eq_sub _ hnm]
      exact (hN n m hn hnm).trans_lt (by linarith)
abbrev CauchyCriterionForComplexSeries := @theorem_3_22

theorem theorem_3_23_terms (a : ℕ → E) (ha : definition_3_21_converges a) :
    definition_3_1 a 0 := by
  obtain ⟨s,hs⟩ := ha
  have ht := (helper_series_limit_iff _ _).mp hs
  have h := (ht.comp (tendsto_add_atTop_nat 1)).sub ht
  apply (helper_limit_iff _ _).mpr
  simpa only [Function.comp_def,Finset.sum_range_succ,add_sub_cancel_left,sub_self] using h
abbrev ConvergentSeriesTermsVanish := @theorem_3_23_terms

theorem theorem_3_23_harmonic :
    definition_3_1 (fun n : ℕ => (1:ℝ)/(n+1)) 0 ∧
    definition_3_21_diverges (fun n : ℕ => (1:ℝ)/(n+1)) := by
  refine ⟨(helper_limit_iff _ _).mpr tendsto_one_div_add_atTop_nhds_zero_nat,?_⟩
  rintro ⟨s,hs⟩
  exact not_tendsto_nhds_of_tendsto_atTop Real.tendsto_sum_range_one_div_nat_succ_atTop s
    ((helper_series_limit_iff _ _).mp hs)
abbrev HarmonicSeriesRefutesVanishingTermsConverse := @theorem_3_23_harmonic

theorem theorem_3_23 :
    (∀ a : ℕ → ℂ, definition_3_21_converges a → definition_3_1 a 0) ∧
    (definition_3_1 (fun n : ℕ => (1:ℝ)/(n+1)) 0 ∧
      definition_3_21_diverges (fun n : ℕ => (1:ℝ)/(n+1))) :=
  ⟨theorem_3_23_terms,theorem_3_23_harmonic⟩
abbrev ConvergentSeriesTermsTendToZero := @theorem_3_23

theorem theorem_3_24 (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    definition_3_21_converges a ↔ sequence_bounded (fun n => ∑ i ∈ Finset.range n, a i) := by
  apply theorem_3_14
  left
  intro n
  dsimp
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right (ha n)
abbrev NonnegativeSeriesConvergeExactlyWhenPartialSumsBounded := @theorem_3_24

theorem helper_nonnegative_series_iff (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    definition_3_21_converges a ↔ Summable a := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := h
    have hb := (((helper_series_limit_iff _ _).mp hs).isCompact_insert_range.isBounded.subset
      (Set.subset_insert s _)).bddAbove
    obtain ⟨C,hC⟩ := hb
    exact summable_of_sum_range_le ha (fun n => hC ⟨n,rfl⟩)
  · rintro ⟨s,hs⟩
    exact ⟨s,(helper_series_limit_iff _ _).mpr hs.tendsto_sum_nat⟩
abbrev NonnegativeOrderedAndUnconditionalSeriesAgree := @helper_nonnegative_series_iff

theorem theorem_3_25a [CompleteSpace E] (a : ℕ → E) (c : ℕ → ℝ)
    (hc : definition_3_21_converges c) (h : ∀ᶠ n in atTop, ‖a n‖ ≤ c n) :
    definition_3_21_converges a := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  apply (theorem_3_22 a).mpr
  intro ε hε
  obtain ⟨N,hN⟩ := (theorem_3_22 c).mp hc ε hε
  refine ⟨max N K,fun n m hn hnm => ?_⟩
  calc
    ‖∑ i ∈ Finset.Ico n m, a i‖ ≤ ∑ i ∈ Finset.Ico n m, c i :=
      norm_sum_le_of_le _ (fun i hi => hK i ((le_max_right N K).trans (hn.trans (Finset.mem_Ico.mp hi).1)))
    _ ≤ ‖∑ i ∈ Finset.Ico n m, c i‖ := le_abs_self _
    _ ≤ ε := hN n m ((le_max_left N K).trans hn) hnm
abbrev EventualSeriesComparison := @theorem_3_25a

theorem theorem_3_25b (a d : ℕ → ℝ)
    (hd : definition_3_21_diverges d) (h : ∀ᶠ n in atTop, 0 ≤ d n ∧ d n ≤ a n) :
    definition_3_21_diverges a := by
  intro ha
  apply hd
  apply theorem_3_25a d a ha
  filter_upwards [h] with n hn
  simpa only [Real.norm_eq_abs,abs_of_nonneg hn.1] using hn.2
abbrev DivergentMinorantForcesSeriesDivergence := @theorem_3_25b

theorem theorem_3_25 :
    (∀ (a : ℕ → ℂ) (c : ℕ → ℝ), definition_3_21_converges c →
      (∀ᶠ n in atTop, ‖a n‖ ≤ c n) → definition_3_21_converges a) ∧
    (∀ a d : ℕ → ℝ, definition_3_21_diverges d →
      (∀ᶠ n in atTop, 0 ≤ d n ∧ d n ≤ a n) → definition_3_21_diverges a) :=
  ⟨theorem_3_25a,theorem_3_25b⟩
abbrev ComparisonTestsForSeries := @theorem_3_25

theorem theorem_3_26_sum (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    definition_3_21 (fun n => x^n) (1/(1-x)) := by
  apply (helper_series_limit_iff _ _).mpr
  simpa only [one_div] using (hasSum_geometric_of_lt_one hx hx1).tendsto_sum_nat
abbrev GeometricSeriesValue := @theorem_3_26_sum

theorem theorem_3_26_diverges (x : ℝ) (hx : 1 ≤ x) :
    definition_3_21_diverges (fun n => x^n) := by
  intro h
  have ht := (helper_limit_iff _ _).mp (theorem_3_23_terms _ h)
  have hb : (1:ℝ) ≤ 0 := ge_of_tendsto' ht (fun n => one_le_pow₀ hx)
  norm_num at hb
abbrev GeometricSeriesDivergesAtAndAboveOne := @theorem_3_26_diverges

theorem theorem_3_26_finite (x : ℝ) (hx : x ≠ 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, x^i = (1-x^n)/(1-x) := by
  rw [geom_sum_eq hx]
  field_simp
  ring
abbrev FiniteGeometricSumIdentity := @theorem_3_26_finite

theorem theorem_3_26 :
    (∀ x : ℝ, 0 ≤ x → x < 1 → definition_3_21 (fun n => x^n) (1/(1-x))) ∧
    (∀ x : ℝ, 1 ≤ x → definition_3_21_diverges (fun n => x^n)) ∧
    (∀ x : ℝ, x ≠ 1 → ∀ n : ℕ, ∑ i ∈ Finset.range n, x^i = (1-x^n)/(1-x)) :=
  ⟨theorem_3_26_sum,theorem_3_26_diverges,theorem_3_26_finite⟩
abbrev GeometricSeriesSumAndDivergence := @theorem_3_26

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
