import Abbott.UnderstandingAnalysis.Chapter02.SeriesCriteria
import Abbott.UnderstandingAnalysis.Chapter02.CompletenessRelationships
import Abbott.UnderstandingAnalysis.Chapter02.Rearrangement

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

noncomputable def AlternatingTerm (a : ℕ+ → ℝ) (n : ℕ+) : ℝ := (-1)^((n:ℕ)+1)*a n
noncomputable def AlternatingSum (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n,(-1)^k*f k

theorem AlternatingSumPositiveBridge (a : ℕ+ → ℝ) (n : ℕ+) :
    PositivePartialSum (AlternatingTerm a) n = AlternatingSum (fun k => a k.succPNat) n := by
  simp [PositivePartialSum,AlternatingTerm,AlternatingSum,Nat.succPNat_coe,pow_add]

theorem exercise_2_7_1_a (a : ℕ+ → ℝ) (ha : Antitone a) (h0 : Tendsto a atTop (𝓝 0)) :
    CauchySeq (PositivePartialSum (AlternatingTerm a)) := by
  have hm : Antitone (fun n : ℕ => a n.succPNat) :=
    ha.comp_monotone OrderIso.pnatIsoNat.symm.monotone
  have ht : Tendsto (fun n : ℕ => a n.succPNat) atTop (𝓝 0) :=
    h0.comp OrderIso.pnatIsoNat.symm.tendsto_atTop
  have hc := hm.cauchySeq_alternating_series_of_tendsto_zero ht
  have he : PositivePartialSum (AlternatingTerm a) =
      (fun n : ℕ+ => AlternatingSum (fun k => a k.succPNat) n) :=
    funext (AlternatingSumPositiveBridge a)
  rw [he]
  exact hc.comp_tendsto PositiveValTendsto
abbrev AlternatingSeriesTestViaCauchyCriterion := exercise_2_7_1_a

theorem theorem_2_7_7 (a : ℕ+ → ℝ) (ha : Antitone a) (h0 : Tendsto a atTop (𝓝 0)) :
    ConvergentSeries (AlternatingTerm a) :=
  (theorem_2_6_4 _).2 (exercise_2_7_1_a a ha h0)
abbrev AlternatingSeriesTest := theorem_2_7_7

theorem theorem_P086L047 (a : ℕ+ → ℝ) (ha : Antitone a) (h0 : Tendsto a atTop (𝓝 0)) :
    ∀ n, 0 ≤ a n := fun n => ha.le_of_tendsto h0 n
abbrev DecreasingNullSequenceIsNonnegative := theorem_P086L047

theorem AlternatingEvenMonotone (f : ℕ → ℝ) (hf : Antitone f) :
    Monotone (fun n => AlternatingSum f (2*n)) := by
  apply monotone_nat_of_le_succ
  intro n
  have he : 2*(n+1)=2*n+1+1 := by omega
  simp only [he,AlternatingSum,Finset.sum_range_succ,pow_add,pow_mul]
  norm_num
  have hh := hf (by omega : 2*n≤2*n+1)
  linarith

theorem AlternatingOddAntitone (f : ℕ → ℝ) (hf : Antitone f) :
    Antitone (fun n => AlternatingSum f (2*n+1)) := by
  apply antitone_nat_of_succ_le
  intro n
  have he : 2*(n+1)+1=(2*n+1)+1+1 := by omega
  change AlternatingSum f (2*(n+1)+1)≤AlternatingSum f (2*n+1)
  rw [he]
  simp only [AlternatingSum,Finset.sum_range_succ,pow_add,pow_mul]
  norm_num
  have hh := hf (by omega : 2*n+1≤2*n+1+1)
  linarith

theorem AlternatingOddEvenDifference (f : ℕ → ℝ) (n : ℕ) :
    AlternatingSum f (2*n+1)-AlternatingSum f (2*n)=f (2*n) := by
  simp [AlternatingSum,Finset.sum_range_succ,pow_mul]

theorem AlternatingLimitFromBrackets (f : ℕ → ℝ) (h0 : Tendsto f atTop (𝓝 0)) (L : ℝ)
    (hbr : ∀ n : ℕ+, AlternatingSum f (2*(n:ℕ)) ≤ L ∧ L ≤ AlternatingSum f (2*(n:ℕ)+1)) :
    Tendsto (AlternatingSum f) atTop (𝓝 L) := by
  have hidx : Tendsto (fun n : ℕ+ => 2*(n:ℕ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega) PositiveValTendsto
  have hnull := h0.comp hidx
  have heven : Tendsto (fun n : ℕ+ => AlternatingSum f (2*(n:ℕ))) atTop (𝓝 L) := by
    rw [definition_2_2_3]
    intro ε hε
    obtain ⟨N,hN⟩ := (definition_2_2_3 _ 0).1 hnull ε hε
    refine ⟨N,fun n hn => ?_⟩
    have hh := (abs_lt.mp (hN n hn)).2
    have hd := AlternatingOddEvenDifference f (n:ℕ)
    have hb := hbr n
    change f (2*(n:ℕ))-0<ε at hh
    rw [abs_lt]
    constructor <;> linarith [hb.1,hb.2]
  have hodd : Tendsto (fun n : ℕ+ => AlternatingSum f (2*(n:ℕ)+1)) atTop (𝓝 L) := by
    have ht := heven.add hnull
    change Tendsto (fun n : ℕ+ => AlternatingSum f (2*(n:ℕ))+f (2*(n:ℕ))) atTop (𝓝 (L+0)) at ht
    have he : (fun n : ℕ+ => AlternatingSum f (2*(n:ℕ))+f (2*(n:ℕ))) =
        fun n : ℕ+ => AlternatingSum f (2*(n:ℕ)+1) := by
      funext n; linarith [AlternatingOddEvenDifference f (n:ℕ)]
    rw [he,add_zero] at ht
    exact ht
  apply TendstoFromResidueClasses (AlternatingSum f) 2 L
  intro r
  fin_cases r
  · simpa using (PositiveCountTendstoIffNat (fun n => AlternatingSum f (2*n)) L).1 heven
  · simpa using (PositiveCountTendstoIffNat (fun n => AlternatingSum f (2*n+1)) L).1 hodd

theorem exercise_2_7_1_b (hNIP : NestedIntervalPrinciple) (a : ℕ+ → ℝ)
    (ha : Antitone a) (h0 : Tendsto a atTop (𝓝 0)) : ConvergentSeries (AlternatingTerm a) := by
  let f : ℕ → ℝ := fun n => a n.succPNat
  have hf : Antitone f := ha.comp_monotone OrderIso.pnatIsoNat.symm.monotone
  have hnon := theorem_P086L047 a ha h0
  obtain ⟨L,hL⟩ := hNIP (fun n => AlternatingSum f (2*(n:ℕ)))
    (fun n => AlternatingSum f (2*(n:ℕ)+1))
    (fun _ _ h => AlternatingEvenMonotone f hf h)
    (fun _ _ h => AlternatingOddAntitone f hf h)
    (fun n => by have hh := AlternatingOddEvenDifference f (n:ℕ); have hp := hnon (2*(n:ℕ)).succPNat; change 0≤f (2*(n:ℕ)) at hp; linarith)
  have ht := AlternatingLimitFromBrackets f (h0.comp OrderIso.pnatIsoNat.symm.tendsto_atTop) L hL
  refine ⟨L,?_⟩
  change Tendsto (PositivePartialSum _) atTop (𝓝 L)
  have he : PositivePartialSum (AlternatingTerm a)=fun n : ℕ+ => AlternatingSum f (n:ℕ) :=
    funext (AlternatingSumPositiveBridge a)
  rw [he]
  exact ht.comp PositiveValTendsto
abbrev AlternatingSeriesTestViaNestedIntervals := exercise_2_7_1_b

theorem exercise_2_7_1_c (hMCT : MonotoneConvergencePrinciple) (a : ℕ+ → ℝ)
    (ha : Antitone a) (h0 : Tendsto a atTop (𝓝 0)) :
    Monotone (fun n : ℕ => AlternatingSum (fun k => a k.succPNat) (2*n)) ∧
    Antitone (fun n : ℕ => AlternatingSum (fun k => a k.succPNat) (2*n+1)) ∧
    ConvergentSeries (AlternatingTerm a) := by
  have hf := ha.comp_monotone OrderIso.pnatIsoNat.symm.monotone
  refine ⟨AlternatingEvenMonotone _ hf,AlternatingOddAntitone _ hf,?_⟩
  apply exercise_2_7_1_b _ a ha h0
  intro u v hu hv huv
  obtain ⟨L,hL⟩ := exercise_2_4_4_b hMCT u v huv hu hv
  exact ⟨L,Set.mem_iInter.1 hL⟩
abbrev AlternatingSeriesTestViaMonotoneEvenAndOddPartialSums := exercise_2_7_1_c

end Abbott.UnderstandingAnalysis.Chapter02
