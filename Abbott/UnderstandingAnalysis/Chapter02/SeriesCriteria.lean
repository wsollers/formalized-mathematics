import Abbott.UnderstandingAnalysis.Chapter02.CauchySequences
import Abbott.UnderstandingAnalysis.Chapter02.RegroupedSeries
import Mathlib.Analysis.SpecificLimits.Normed

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

def ConvergentSeries (a : ℕ+ → ℝ) : Prop := ∃ L, OrderedSeriesSum a L

theorem theorem_2_7_1_i (a : ℕ+ → ℝ) (A c : ℝ) (h : OrderedSeriesSum a A) :
    OrderedSeriesSum (fun n => c*a n) (c*A) := by
  have he : PositivePartialSum (fun n => c*a n)=fun n => c*PositivePartialSum a n := by
    funext n; simp [PositivePartialSum,Finset.mul_sum]
  change Tendsto (PositivePartialSum _) atTop (𝓝 (c*A))
  rw [he]
  exact tendsto_const_nhds.mul h
abbrev ScaleConvergentSeries := theorem_2_7_1_i

theorem theorem_2_7_1_ii (a b : ℕ+ → ℝ) (A B : ℝ)
    (ha : OrderedSeriesSum a A) (hb : OrderedSeriesSum b B) :
    OrderedSeriesSum (fun n => a n+b n) (A+B) := by
  have he : PositivePartialSum (fun n => a n+b n)=fun n => PositivePartialSum a n+PositivePartialSum b n := by
    funext n; simp [PositivePartialSum,Finset.sum_add_distrib]
  change Tendsto (PositivePartialSum _) atTop (𝓝 (A+B))
  rw [he]
  exact ha.add hb
abbrev AddConvergentSeries := theorem_2_7_1_ii

theorem PartialSumDifference (a : ℕ+ → ℝ) (m n : ℕ+) (hmn : m ≤ n) :
    PositivePartialSum a n-PositivePartialSum a m=
      ∑ k ∈ Finset.Ico (m:ℕ) (n:ℕ),a k.succPNat := by
  have h : PositivePartialSum a m + (∑ k ∈ Finset.Ico (m:ℕ) (n:ℕ),a k.succPNat) =
      PositivePartialSum a n :=
    Finset.sum_range_add_sum_Ico (fun k => a k.succPNat) hmn
  rw [← h]
  ring

theorem theorem_2_7_2 (a : ℕ+ → ℝ) : ConvergentSeries a ↔
    ∀ ε > 0, ∃ N : ℕ+, ∀ m ≥ N, ∀ n > m,
      |∑ k ∈ Finset.Ico (m:ℕ) (n:ℕ),a k.succPNat| < ε := by
  change (∃ L,Tendsto (PositivePartialSum a) atTop (𝓝 L)) ↔ _
  rw [theorem_2_6_4,definition_2_6_1]
  constructor
  · intro h ε hε
    obtain ⟨N,hN⟩ := h ε hε
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [← PartialSumDifference a m n hn.le]
    exact hN n (hm.trans hn.le) m hm
  · intro h ε hε
    obtain ⟨N,hN⟩ := h ε hε
    refine ⟨N,fun m hm n hn => ?_⟩
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · rw [abs_sub_comm,PartialSumDifference a m n hmn.le]
      exact hN m hm n hmn
    · simpa using hε
    · rw [PartialSumDifference a n m hnm.le]
      exact hN n hn m hnm
abbrev CauchyCriterionForSeries := theorem_2_7_2

theorem theorem_2_7_3 (a : ℕ+ → ℝ) (h : ConvergentSeries a) : Tendsto a atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := h
  have hn := (PositiveCountTendstoIffNat (fun n => ∑ k ∈ Finset.range n,a k.succPNat) L).1 hL
  have hh := (hn.comp (tendsto_add_atTop_nat 1)).sub hn
  have he : (fun n : ℕ => (∑ k ∈ Finset.range (n+1),a k.succPNat)-
      ∑ k ∈ Finset.range n,a k.succPNat) = a ∘ OrderIso.pnatIsoNat.symm := by
    funext n
    simp [Finset.sum_range_succ,OrderIso.pnatIsoNat_symm_apply]
  have ht : Tendsto (a ∘ OrderIso.pnatIsoNat.symm) atTop (𝓝 0) := by
    rw [← he]
    simpa only [Function.comp_def,sub_self] using hh
  simpa only [Function.comp_def,OrderIso.symm_apply_apply] using ht.comp OrderIso.pnatIsoNat.tendsto_atTop
abbrev TermsOfConvergentSeriesTendToZero := theorem_2_7_3

theorem theorem_2_7_4_i (a b : ℕ+ → ℝ) (ha : ∀ n, 0 ≤ a n) (hab : ∀ n, a n ≤ b n)
    (hb : ConvergentSeries b) : ConvergentSeries a := by
  rw [theorem_2_7_2] at hb ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := hb ε hε
  refine ⟨N,fun m hm n hn => ?_⟩
  have ha' : 0 ≤ ∑ k ∈ Finset.Ico (m:ℕ) (n:ℕ), a k.succPNat :=
    Finset.sum_nonneg (fun k _ => ha _)
  have hb' : 0 ≤ ∑ k ∈ Finset.Ico (m:ℕ) (n:ℕ), b k.succPNat :=
    Finset.sum_nonneg (fun k _ => (ha _).trans (hab _))
  rw [abs_of_nonneg ha']
  have hh := hN m hm n hn
  rw [abs_of_nonneg hb'] at hh
  exact (Finset.sum_le_sum (fun k _ => hab _)).trans_lt hh
abbrev ComparisonTestForConvergence := theorem_2_7_4_i

theorem theorem_2_7_4_ii (a b : ℕ+ → ℝ) (ha : ∀ n, 0 ≤ a n) (hab : ∀ n, a n ≤ b n)
    (hd : ¬ ConvergentSeries a) : ¬ ConvergentSeries b :=
  fun hb => hd (theorem_2_7_4_i a b ha hab hb)
abbrev ComparisonTestForDivergence := theorem_2_7_4_ii

theorem theorem_2_7_6 (a : ℕ+ → ℝ) (h : ConvergentSeries (fun n => |a n|)) :
    ConvergentSeries a := by
  rw [theorem_2_7_2] at h ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨N,fun m hm n hn => ?_⟩
  have hh := hN m hm n hn
  rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))] at hh
  exact (Finset.abs_sum_le_sum_abs _ _).trans_lt hh
abbrev AbsoluteConvergenceTest := theorem_2_7_6

def definition_2_7_8_i (a : ℕ+ → ℝ) : Prop := ConvergentSeries (fun n => |a n|)
abbrev AbsolutelyConvergentSeries := definition_2_7_8_i

def definition_2_7_8_ii (a : ℕ+ → ℝ) : Prop := ConvergentSeries a ∧ ¬ AbsolutelyConvergentSeries a
abbrev ConditionallyConvergentSeries := definition_2_7_8_ii

theorem HasSumOrderedSeries (a : ℕ+ → ℝ) (L : ℝ) (h : HasSum a L) : OrderedSeriesSum a L := by
  have hn := (Equiv.hasSum_iff (f := a) Equiv.pnatEquivNat.symm).2 h
  exact hn.tendsto_sum_nat.comp PositiveValTendsto

theorem SummableConvergentSeries (a : ℕ+ → ℝ) (h : Summable a) : ConvergentSeries a :=
  ⟨_,HasSumOrderedSeries a _ h.hasSum⟩

theorem AbsoluteConvergenceIffSummable (a : ℕ+ → ℝ) : AbsolutelyConvergentSeries a ↔ Summable a := by
  change ConvergentSeries (fun n => |a n|) ↔ _
  rw [show ConvergentSeries (fun n => |a n|) ↔ Summable (fun n => |a n|) from
    NonnegativeSeriesSummable _ (fun n => abs_nonneg _)]
  exact summable_abs_iff

end Abbott.UnderstandingAnalysis.Chapter02
