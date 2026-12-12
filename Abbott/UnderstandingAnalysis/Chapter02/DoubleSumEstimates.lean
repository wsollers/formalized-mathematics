import Abbott.UnderstandingAnalysis.Chapter02.DoubleSummation

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem SquareGridFiniteSum (n : ℕ) : RectangularPartialSum DoubleSeriesGrid n n=
    ∑ j ∈ Finset.range n,-(1/2:ℝ)^j := by
  unfold RectangularPartialSum definition_P091L090
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j+1≤n := Finset.mem_range.mp hj
  change (∑ i ∈ Finset.range n,DoubleSeriesGridZero i j)=_
  rw [← DoubleGridColumnFiniteSum j]
  symm
  apply Finset.sum_subset (Finset.range_mono hjn)
  intro i _ hi
  have hji : j < i := by simp only [Finset.mem_range,not_lt] at hi; omega
  simp [DoubleSeriesGridZero,hji]

theorem exercise_2_8_1 :
    Tendsto (fun n : ℕ+ => RectangularPartialSum DoubleSeriesGrid n n) atTop (𝓝 (-2)) ∧
    (∑' i : ℕ+,∑' j : ℕ+,DoubleSeriesGrid i j)=0 ∧
    (∑' j : ℕ+,∑' i : ℕ+,DoubleSeriesGrid i j)= -2 := by
  refine ⟨?_,theorem_P053L129.tsum_eq,theorem_P053L174.tsum_eq⟩
  have ht := theorem_P052L008.neg.tendsto_sum_nat.comp PositiveValTendsto
  simpa only [Function.comp_def,SquareGridFiniteSum] using ht
abbrev OpeningGridSquareSumAgreesWithColumnsButNotRows := exercise_2_8_1

theorem FiniteSumAbsoluteDifference {α : Type*} [DecidableEq α] (f : α → ℝ)
    (s t : Finset α) (hst : s⊆t) :
    |(∑ i ∈ t,f i)-(∑ i ∈ s,f i)|≤(∑ i ∈ t,|f i|)-(∑ i ∈ s,|f i|) := by
  rw [← Finset.sum_sdiff_eq_sub hst,← Finset.sum_sdiff_eq_sub hst]
  exact Finset.abs_sum_le_sum_abs _ _

theorem SquareAbsoluteDifference (a : ℕ+ → ℕ+ → ℝ) (m n : ℕ) (hmn : m≤n) :
    |RectangularPartialSum a n n-RectangularPartialSum a m m|≤
      RectangularPartialSum (fun i j => |a i j|) n n-
      RectangularPartialSum (fun i j => |a i j|) m m := by
  have hh := FiniteSumAbsoluteDifference (fun p : ℕ×ℕ => a p.1.succPNat p.2.succPNat)
    ((Finset.range m)×ˢ(Finset.range m)) ((Finset.range n)×ˢ(Finset.range n))
    (Finset.product_subset_product (Finset.range_mono hmn) (Finset.range_mono hmn))
  simpa only [Finset.sum_product,RectangularPartialSum,definition_P091L090] using hh

theorem exercise_2_8_3_b (a : ℕ+ → ℕ+ → ℝ)
    (h : CauchySeq (fun n : ℕ+ => RectangularPartialSum (fun i j => |a i j|) n n)) :
    ∃ S,Tendsto (fun n : ℕ+ => RectangularPartialSum a n n) atTop (𝓝 S) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.2
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.1 h ε hε
  refine ⟨N,fun n hn => ?_⟩
  have hh := SquareAbsoluteDifference a N n hn
  have hc := hN n hn
  rw [Real.dist_eq] at hc ⊢
  exact hh.trans_lt ((le_abs_self _).trans_lt hc)
abbrev CauchyAbsoluteSquaresForceSignedSquareConvergence := exercise_2_8_3_b

theorem AbsoluteRectangleBound (a : ℕ+ → ℕ+ → ℝ) (h : IteratedAbsoluteConvergence a) (m n : ℕ) :
    RectangularPartialSum (fun i j => |a i j|) m n≤∑' p : ℕ+×ℕ+,|a p.1 p.2| := by
  have hs := SummableNatGrid (fun i j => |a i j|) ((IteratedAbsoluteIffSummable a).1 h).abs
  have hh := hs.summable.sum_le_tsum ((Finset.range m)×ˢ(Finset.range n))
    (fun _ _ => abs_nonneg _)
  rw [hs.tsum_eq] at hh
  simpa only [Finset.sum_product,RectangularPartialSum,definition_P091L090] using hh

theorem AbsoluteRectangleSupremum (a : ℕ+ → ℕ+ → ℝ) (h : IteratedAbsoluteConvergence a) :
    IsLUB (Set.range (fun p : ℕ×ℕ => RectangularPartialSum (fun i j => |a i j|) p.1 p.2))
      (∑' p : ℕ+×ℕ+,|a p.1 p.2|) :=
  IsLUB.range_of_tendsto (fun p => AbsoluteRectangleBound a h p.1 p.2)
    (RectangularSumsTendsto _ ((IteratedAbsoluteIffSummable a).1 h).abs)

theorem exercise_2_8_4_a (a : ℕ+ → ℕ+ → ℝ) (h : IteratedAbsoluteConvergence a) (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ,∀ m n,N≤m→N≤n→
      (∑' p : ℕ+×ℕ+,|a p.1 p.2|)-ε/2<RectangularPartialSum (fun i j => |a i j|) m n ∧
      RectangularPartialSum (fun i j => |a i j|) m n≤∑' p : ℕ+×ℕ+,|a p.1 p.2| := by
  have ht := RectangularSumsTendsto (fun i j => |a i j|) ((IteratedAbsoluteIffSummable a).1 h).abs
  have he := ht.eventually (lt_mem_nhds (show (∑' p : ℕ+×ℕ+,|a p.1 p.2|)-ε/2<
    ∑' p : ℕ+×ℕ+,|a p.1 p.2| by linarith))
  obtain ⟨N,hN⟩ := eventually_atTop_prod_self.1 he
  exact ⟨N,fun m n hm hn => ⟨hN m n hm hn,AbsoluteRectangleBound a h m n⟩⟩
abbrev AbsoluteRectanglesApproachTheirSupremum := exercise_2_8_4_a

theorem exercise_2_8_4_b (a : ℕ+ → ℕ+ → ℝ) (h : IteratedAbsoluteConvergence a) (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ,∀ m n,N≤m→N≤n→
      |RectangularPartialSum a m n-(∑' p : ℕ+×ℕ+,a p.1 p.2)|<ε := by
  have he := (Metric.tendsto_nhds.1 (RectangularSumsTendsto a ((IteratedAbsoluteIffSummable a).1 h))) ε hε
  simpa only [Real.dist_eq] using eventually_atTop_prod_self.1 he
abbrev SignedRectanglesConvergeUniformlyBeyondASquare := exercise_2_8_4_b

end Abbott.UnderstandingAnalysis.Chapter02
