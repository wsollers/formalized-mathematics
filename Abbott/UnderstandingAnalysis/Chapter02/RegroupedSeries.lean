import Abbott.UnderstandingAnalysis.Chapter02.Subsequences
import Abbott.UnderstandingAnalysis.Chapter02.CesaroMeans
import Mathlib.Algebra.BigOperators.Intervals

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

noncomputable def ConsecutiveBlockSum (a : ℕ+ → ℝ) (c : ℕ → ℕ) (n : ℕ+) : ℝ :=
  ∑ k ∈ Finset.Ico (c n.natPred) (c (n.natPred+1)), a k.succPNat

theorem RegroupedPartialSum (a : ℕ+ → ℝ) (c : ℕ → ℕ)
    (hc : Monotone c) (h0 : c 0=0) (n : ℕ) :
    (∑ k ∈ Finset.range n, ConsecutiveBlockSum a c k.succPNat) =
      ∑ k ∈ Finset.range (c n), a k.succPNat := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    simpa only [ConsecutiveBlockSum,PNat.natPred,Nat.succPNat_coe,Nat.succ_sub_one] using
      Finset.sum_range_add_sum_Ico (fun k => a k.succPNat) (hc (Nat.le_succ n))

theorem exercise_2_5_3_a (a : ℕ+ → ℝ) (c : ℕ → ℕ) (hc : StrictMono c)
    (h0 : c 0=0) (L : ℝ) (h : OrderedSeriesSum a L) :
    OrderedSeriesSum (ConsecutiveBlockSum a c) L := by
  have hn : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, a k.succPNat) atTop (𝓝 L) :=
    (PositiveCountTendstoIffNat _ _).1 h
  have hh := (hn.comp hc.tendsto_atTop).comp PositiveValTendsto
  have he : PositivePartialSum (ConsecutiveBlockSum a c) =
      fun n : ℕ+ => ∑ k ∈ Finset.range (c (n:ℕ)), a k.succPNat := by
    funext n
    exact RegroupedPartialSum a c hc.monotone h0 n
  change Tendsto (PositivePartialSum _) atTop (𝓝 L)
  rw [he]
  exact hh
abbrev ConsecutiveRegroupingPreservesConvergentSeriesSum := exercise_2_5_3_a

theorem GrandiPartialSum (n : ℕ+) :
    PositivePartialSum AlternatingSigns n = (AlternatingSigns n-1)/2 := by
  simpa only [PositivePartialSum,AlternatingSigns,Nat.succPNat_coe,Nat.succ_eq_add_one] using
    AlternatingFiniteSumFormula (n:ℕ)

theorem exercise_2_5_3_b : ¬ ∃ L, OrderedSeriesSum AlternatingSigns L := by
  rintro ⟨L,hL⟩
  apply AlternatingSignsDivergent
  refine ⟨2*L+1,?_⟩
  have he : AlternatingSigns = fun n => 2*PositivePartialSum AlternatingSigns n+1 := by
    funext n; rw [GrandiPartialSum]; ring
  rw [he]
  exact (tendsto_const_nhds.mul hL).add tendsto_const_nhds
abbrev GrandiSeriesDoesNotSatisfyRegroupingConvergenceHypothesis := exercise_2_5_3_b

end Abbott.UnderstandingAnalysis.Chapter02
