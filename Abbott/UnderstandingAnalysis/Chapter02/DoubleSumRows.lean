import Abbott.UnderstandingAnalysis.Chapter02.DoubleSumEstimates

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem FiniteRowsTendsto (a : ℕ+ → ℕ+ → ℝ) (h : IteratedAbsoluteConvergence a) (m : ℕ) :
    Tendsto (fun n : ℕ => RectangularPartialSum a m n) atTop
      (𝓝 (∑ i ∈ Finset.range m,∑' j,a i.succPNat j)) := by
  apply tendsto_finsetSum
  intro i _
  have hs := ((IteratedAbsoluteIffSummable a).1 h).prod_factor i.succPNat
  have ht := (Equiv.hasSum_iff (f := a i.succPNat) Equiv.pnatEquivNat.symm).2 hs.hasSum
  exact ht.tendsto_sum_nat

theorem RectangleBoundPassesToRows (a : ℕ+ → ℕ+ → ℝ) (h : IteratedAbsoluteConvergence a)
    (N m : ℕ) (S ε : ℝ) (hb : ∀ n,N≤n→|RectangularPartialSum a m n-S|<ε) :
    |(∑ i ∈ Finset.range m,∑' j,a i.succPNat j)-S|≤ε := by
  have ht := ((FiniteRowsTendsto a h m).sub_const S).abs
  exact le_of_tendsto ht (eventually_atTop.2 ⟨N,fun n hn => le_of_lt (hb n hn)⟩)

theorem exercise_2_8_5_a (a : ℕ+ → ℕ+ → ℝ) (h : IteratedAbsoluteConvergence a) :
    (∀ ε : ℝ,0<ε→∃ N : ℕ,∀ m,N≤m→
      |(∑ i ∈ Finset.range m,∑' j,a i.succPNat j)-(∑' p : ℕ+×ℕ+,a p.1 p.2)|≤ε) ∧
    OrderedSeriesSum (fun i => ∑' j,a i j) (∑' p : ℕ+×ℕ+,a p.1 p.2) := by
  constructor
  · intro ε hε
    obtain ⟨N,hN⟩ := exercise_2_8_4_b a h ε hε
    exact ⟨N,fun m hm => RectangleBoundPassesToRows a h N m _ ε (fun n hn => hN m n hm hn)⟩
  · have hs := (IteratedAbsoluteIffSummable a).1 h
    have he : (∑' p : ℕ+×ℕ+,a p.1 p.2)=∑' i,∑' j,a i j := hs.tsum_prod
    rw [he]
    exact HasSumOrderedSeries _ _ hs.prod.hasSum
abbrev RowLimitsPreserveTheRectangularErrorBound := exercise_2_8_5_a

theorem exercise_2_8_5_b (a : ℕ+ → ℕ+ → ℝ) (h : IteratedAbsoluteConvergence a) :
    (∀ j,AbsolutelyConvergentSeries (fun i => a i j)) ∧
    OrderedSeriesSum (fun j => ∑' i,a i j) (∑' p : ℕ+×ℕ+,a p.1 p.2) := by
  have hs := (IteratedAbsoluteIffSummable a).1 h
  refine ⟨fun j => (AbsoluteConvergenceIffSummable _).2 (hs.prod_symm.prod_factor j),?_⟩
  have he : (∑' p : ℕ+×ℕ+,a p.1 p.2)=∑' j,∑' i,a i j := hs.tsum_prod.trans hs.tsum_comm.symm
  rw [he]
  exact HasSumOrderedSeries _ _ hs.prod_symm.prod.hasSum
abbrev ColumnsConvergeAbsolutelyAndGiveTheSameDoubleSum := exercise_2_8_5_b

end Abbott.UnderstandingAnalysis.Chapter02
