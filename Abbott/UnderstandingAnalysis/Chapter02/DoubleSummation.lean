import Abbott.UnderstandingAnalysis.Chapter02.AbsoluteSeries
import Abbott.UnderstandingAnalysis.Chapter02.DoubleSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

noncomputable def definition_P091L090 (a : ℕ+ → ℕ+ → ℝ) (m n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m,∑ j ∈ Finset.range n,a i.succPNat j.succPNat
noncomputable abbrev RectangularPartialSum := definition_P091L090

def definition_P092L026 (a : ℕ+ → ℕ+ → ℝ) : Prop :=
  ∃ b : ℕ+ → ℝ,(∀ i,OrderedSeriesSum (fun j => |a i j|) (b i)) ∧ ConvergentSeries b
abbrev IteratedAbsoluteConvergence := definition_P092L026

theorem IteratedAbsoluteIffSummable (a : ℕ+ → ℕ+ → ℝ) :
    IteratedAbsoluteConvergence a ↔ Summable (Function.uncurry a) := by
  rw [← summable_abs_iff]
  change IteratedAbsoluteConvergence a ↔ Summable (fun p : ℕ+×ℕ+ => |a p.1 p.2|)
  rw [summable_prod_of_nonneg (fun p => abs_nonneg (a p.1 p.2))]
  constructor
  · rintro ⟨b,hb,hconv⟩
    have hsum (i : ℕ+) : HasSum (fun j => |a i j|) (b i) :=
      (NonnegativeSeriesHasSum _ (fun _ => abs_nonneg _) _).1 (hb i)
    refine ⟨fun i => (hsum i).summable,?_⟩
    have he : b=fun i => ∑' j,|a i j| := funext (fun i => (hsum i).tsum_eq.symm)
    rw [← he]
    exact (NonnegativeSeriesSummable b (fun i => (hsum i).nonneg (fun _ => abs_nonneg _))).1 hconv
  · rintro ⟨hrows,houter⟩
    refine ⟨fun i => ∑' j,|a i j|,fun i => HasSumOrderedSeries _ _ (hrows i).hasSum,
      SummableConvergentSeries _ houter⟩

theorem exercise_2_8_2 (a : ℕ+ → ℕ+ → ℝ) (h : IteratedAbsoluteConvergence a) :
    ∃ b : ℕ+ → ℝ,(∀ i,OrderedSeriesSum (a i) (b i)) ∧ ConvergentSeries b := by
  have hs := (IteratedAbsoluteIffSummable a).1 h
  exact ⟨fun i => ∑' j,a i j,fun i => HasSumOrderedSeries _ _ (hs.prod_factor i).hasSum,
    SummableConvergentSeries _ hs.prod⟩
abbrev AbsoluteIteratedConvergenceImpliesIteratedConvergence := exercise_2_8_2

theorem SummableNatGrid (a : ℕ+ → ℕ+ → ℝ) (h : Summable (Function.uncurry a)) :
    HasSum (fun p : ℕ×ℕ => a p.1.succPNat p.2.succPNat) (∑' p : ℕ+×ℕ+,a p.1 p.2) := by
  have he := (Equiv.hasSum_iff (f := Function.uncurry a)
    (Equiv.prodCongr Equiv.pnatEquivNat.symm Equiv.pnatEquivNat.symm)).2 h.hasSum
  exact he

theorem RectangularSumsTendsto (a : ℕ+ → ℕ+ → ℝ) (h : Summable (Function.uncurry a)) :
    Tendsto (fun p : ℕ×ℕ => RectangularPartialSum a p.1 p.2) atTop (𝓝 (∑' p : ℕ+×ℕ+,a p.1 p.2)) := by
  have ht := tendsto_finsetProd_atTop.comp
    (tendsto_finset_range.prod_atTop tendsto_finset_range)
  have hh := (SummableNatGrid a h).comp ht
  convert hh using 1
  funext p
  simp only [Function.comp_def,Prod.map_fst,Prod.map_snd,Finset.sum_product,
    RectangularPartialSum,definition_P091L090]

theorem SquareSumsTendsto (a : ℕ+ → ℕ+ → ℝ) (h : Summable (Function.uncurry a)) :
    Tendsto (fun n : ℕ+ => RectangularPartialSum a n n) atTop (𝓝 (∑' p : ℕ+×ℕ+,a p.1 p.2)) := by
  have ht : Tendsto (fun n : ℕ+ => ((n:ℕ),(n:ℕ))) atTop atTop := by
    exact tendsto_atTop_diagonal.comp PositiveValTendsto
  convert (RectangularSumsTendsto a h).comp ht using 1 <;> rfl

theorem theorem_2_8_1 (a : ℕ+ → ℕ+ → ℝ) (h : IteratedAbsoluteConvergence a) :
    ∃ S, OrderedSeriesSum (fun i => ∑' j,a i j) S ∧
      OrderedSeriesSum (fun j => ∑' i,a i j) S ∧
      Tendsto (fun n : ℕ+ => RectangularPartialSum a n n) atTop (𝓝 S) := by
  have hs := (IteratedAbsoluteIffSummable a).1 h
  refine ⟨∑' p : ℕ+×ℕ+,a p.1 p.2,?_,?_,SquareSumsTendsto a hs⟩
  · have he : (∑' p : ℕ+×ℕ+,a p.1 p.2)=∑' i,∑' j,a i j := hs.tsum_prod
    rw [he]
    exact HasSumOrderedSeries _ _ hs.prod.hasSum
  · have he : (∑' p : ℕ+×ℕ+,a p.1 p.2)=∑' j,∑' i,a i j := hs.tsum_prod.trans hs.tsum_comm.symm
    rw [he]
    exact HasSumOrderedSeries _ _ hs.prod_symm.prod.hasSum
abbrev AbsolutelyConvergentDoubleSumsAgreeInBothOrdersAndSquares := theorem_2_8_1

theorem exercise_2_8_3_a (a : ℕ+ → ℕ+ → ℝ) (h : IteratedAbsoluteConvergence a) :
    ∃ B,Tendsto (fun n : ℕ+ => RectangularPartialSum (fun i j => |a i j|) n n) atTop (𝓝 B) := by
  exact ⟨_,SquareSumsTendsto _ ((IteratedAbsoluteIffSummable a).1 h).abs⟩
abbrev AbsoluteSquarePartialSumsConverge := exercise_2_8_3_a

end Abbott.UnderstandingAnalysis.Chapter02
