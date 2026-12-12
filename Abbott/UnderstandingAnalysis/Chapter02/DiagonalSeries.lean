import Abbott.UnderstandingAnalysis.Chapter02.DoubleSummation
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.Normed.Ring.InfiniteSum

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

/-- Nat index k is the book's diagonal numbered k+2. -/
noncomputable def definition_P094L013 (a : ℕ+ → ℕ+ → ℝ) (k : ℕ) : ℝ :=
  ∑ p ∈ Finset.antidiagonal k,a p.1.succPNat p.2.succPNat
noncomputable abbrev DiagonalTerm := definition_P094L013

theorem DiagonalHasSum (a : ℕ+ → ℕ+ → ℝ) (h : Summable (Function.uncurry a)) :
    HasSum (DiagonalTerm a) (∑' p : ℕ+×ℕ+,a p.1 p.2) := by
  have hs := SummableNatGrid a h
  have ht := (Equiv.hasSum_iff (f := fun p : ℕ×ℕ => a p.1.succPNat p.2.succPNat)
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).2 hs
  apply ht.sigma
  intro n
  convert (hasSum_fintype (fun p : Finset.antidiagonal n => a p.val.1.succPNat p.val.2.succPNat)) using 1
  all_goals first | rfl | exact (Finset.sum_coe_sort (Finset.antidiagonal n)
    (fun p : ℕ×ℕ => a p.1.succPNat p.2.succPNat)).symm

theorem exercise_2_8_6_a (a : ℕ+ → ℕ+ → ℝ) (h : IteratedAbsoluteConvergence a) :
    Summable (fun k => |DiagonalTerm a k|) :=
  (DiagonalHasSum a ((IteratedAbsoluteIffSummable a).1 h)).summable.abs
abbrev DiagonalSeriesConvergesAbsolutely := exercise_2_8_6_a

theorem exercise_2_8_6_b (a : ℕ+ → ℕ+ → ℝ) (h : IteratedAbsoluteConvergence a) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,DiagonalTerm a k) atTop
      (𝓝 (∑' p : ℕ+×ℕ+,a p.1 p.2)) :=
  (DiagonalHasSum a ((IteratedAbsoluteIffSummable a).1 h)).tendsto_sum_nat
abbrev DiagonalSeriesHasTheSquareSum := exercise_2_8_6_b

noncomputable def definition_P094L056 (a b : ℕ+ → ℝ) : ℕ → ℝ := DiagonalTerm (fun i j => a i*b j)
noncomputable abbrev CauchyProduct := definition_P094L056

theorem exercise_2_8_7_a (a b : ℕ+ → ℝ) (ha : AbsolutelyConvergentSeries a)
    (hb : AbsolutelyConvergentSeries b) : IteratedAbsoluteConvergence (fun i j => a i*b j) := by
  apply (IteratedAbsoluteIffSummable _).2
  have ha' := ((AbsoluteConvergenceIffSummable a).1 ha).norm
  have hb' := ((AbsoluteConvergenceIffSummable b).1 hb).norm
  exact summable_mul_of_summable_norm ha' hb'
abbrev ProductArrayIsAbsolutelySummable := exercise_2_8_7_a

theorem ProductSquareIdentity (a b : ℕ+ → ℝ) (n : ℕ+) :
    RectangularPartialSum (fun i j => a i*b j) n n=PositivePartialSum a n*PositivePartialSum b n := by
  simp only [RectangularPartialSum,definition_P091L090,PositivePartialSum,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

theorem exercise_2_8_7_b (a b : ℕ+ → ℝ) (A B : ℝ)
    (ha : AbsolutelyConvergentSeries a) (hb : AbsolutelyConvergentSeries b)
    (hA : OrderedSeriesSum a A) (hB : OrderedSeriesSum b B) :
    Tendsto (fun n : ℕ+ => RectangularPartialSum (fun i j => a i*b j) n n) atTop (𝓝 (A*B)) ∧
    OrderedSeriesSum (fun i => ∑' j,a i*b j) (A*B) ∧
    OrderedSeriesSum (fun j => ∑' i,a i*b j) (A*B) ∧
    HasSum (CauchyProduct a b) (A*B) := by
  have hab := exercise_2_8_7_a a b ha hb
  have hs := (IteratedAbsoluteIffSummable _).1 hab
  have hsa := (SummableOrderedSumIffHasSum a ((AbsoluteConvergenceIffSummable a).1 ha) A).1 hA
  have hsb := (SummableOrderedSumIffHasSum b ((AbsoluteConvergenceIffSummable b).1 hb) B).1 hB
  have hprod := hsa.mul hsb hs
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [ProductSquareIdentity] using hA.mul hB
  · have ht := HasSumOrderedSeries _ _ hs.prod.hasSum
    change OrderedSeriesSum (fun i => ∑' j,a i*b j) (∑' i,∑' j,a i*b j) at ht
    have he : (∑' i,∑' j,a i*b j)=A*B := hs.tsum_prod.symm.trans hprod.tsum_eq
    rw [he] at ht
    exact ht
  · have ht := HasSumOrderedSeries _ _ hs.prod_symm.prod.hasSum
    change OrderedSeriesSum (fun j => ∑' i,a i*b j) (∑' j,∑' i,a i*b j) at ht
    have he : (∑' j,∑' i,a i*b j)=A*B := hs.tsum_comm.trans (hs.tsum_prod.symm.trans hprod.tsum_eq)
    rw [he] at ht
    exact ht
  · have ht := DiagonalHasSum (fun i j => a i*b j) hs
    rw [hprod.tsum_eq] at ht
    exact ht
abbrev AbsoluteCauchyProductAndBothIteratedSumsEqualProductOfSums := exercise_2_8_7_b

end Abbott.UnderstandingAnalysis.Chapter02
