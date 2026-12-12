import Abbott.UnderstandingAnalysis.Chapter02.DiagonalSeries
import Mathlib.Algebra.Order.CauSeq.BigOperators

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem OrderedSumNatBridge (a : ℕ+ → ℝ) (A : ℝ) (h : OrderedSeriesSum a A) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,a k.succPNat) atTop (𝓝 A) :=
  (PositiveCountTendstoIffNat _ A).1 h

theorem RealCauchyIsCauSeq (a : ℕ → ℝ) (h : CauchySeq a) : IsCauSeq abs a := by
  intro ε hε
  simpa only [Real.dist_eq] using Metric.cauchySeq_iff'.1 h ε hε

theorem CauchyProductTermFormula (a b : ℕ+ → ℝ) (n : ℕ) :
    CauchyProduct a b n=∑ k ∈ Finset.range (n+1),a k.succPNat*b (n-k).succPNat :=
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i.succPNat*b j.succPNat) n

theorem theorem_P095L087 (a b : ℕ+ → ℝ) (A B : ℝ)
    (ha : AbsolutelyConvergentSeries a) (hA : OrderedSeriesSum a A) (hB : OrderedSeriesSum b B) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,CauchyProduct a b k) atTop (𝓝 (A*B)) := by
  have hAn := OrderedSumNatBridge a A hA
  have hBn := OrderedSumNatBridge b B hB
  obtain ⟨C,hC⟩ := ha
  have hCn := OrderedSumNatBridge (fun n => |a n|) C hC
  have hca := RealCauchyIsCauSeq _ hCn.cauchySeq
  have hcb := RealCauchyIsCauSeq _ hBn.cauchySeq
  have hd : Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n,a k.succPNat)*(∑ k ∈ Finset.range n,b k.succPNat)-
      ∑ k ∈ Finset.range n,CauchyProduct a b k) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨N,hN⟩ := cauchy_product (abv := abs) hca hcb ε hε
    refine eventually_atTop.2 ⟨N,fun n hn => ?_⟩
    simpa only [Real.dist_eq,sub_zero,CauchyProductTermFormula] using hN n hn
  have ht := (hAn.mul hBn).sub hd
  simpa only [sub_sub_cancel,sub_zero] using ht
abbrev OneAbsoluteFactorSufficesForTheCauchyProduct := theorem_P095L087

end Abbott.UnderstandingAnalysis.Chapter02
