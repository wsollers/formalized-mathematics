import Abbott.UnderstandingAnalysis.Chapter02.SeriesCounterexamples
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem NonnegativeDivergentSeriesAtTop (a : ℕ+ → ℝ) (ha : ∀ n,0≤a n) (h : ¬ ConvergentSeries a) :
    Tendsto (PositivePartialSum a) atTop atTop := by
  have hn : ¬ Summable (fun n : ℕ => a n.succPNat) := by
    intro hs
    apply h
    exact SummableConvergentSeries a ((Equiv.summable_iff (f := a) Equiv.pnatEquivNat.symm).1 hs)
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => ha n.succPNat)).1 hn
  exact ht.comp PositiveValTendsto

theorem ConditionalPositivePartDivergent (a : ℕ+ → ℝ) (h : ConditionallyConvergentSeries a) :
    ¬ ConvergentSeries (fun n => max (a n) 0) := by
  intro hp
  have hh := ConvergentSeriesSub _ a (ConvergentSeriesScale _ 2 hp) h.1
  have he : (fun n => 2*max (a n) 0-a n)=fun n => |a n| := by
    funext n
    rcases le_total 0 (a n) with hn|hn
    · rw [max_eq_left hn,abs_of_nonneg hn]; ring
    · rw [max_eq_right hn,abs_of_nonpos hn]; ring
  rw [he] at hh
  exact h.2 hh

theorem NegatedConditionalSeries (a : ℕ+ → ℝ) (h : ConditionallyConvergentSeries a) :
    ConditionallyConvergentSeries (fun n => -a n) := by
  constructor
  · simpa only [neg_one_mul] using ConvergentSeriesScale a (-1) h.1
  · simpa only [AbsolutelyConvergentSeries,definition_2_7_8_i,abs_neg] using h.2

theorem theorem_P095L065 (a : ℕ+ → ℝ) (h : ConditionallyConvergentSeries a) :
    Tendsto (PositivePartialSum (fun n => max (a n) 0)) atTop atTop ∧
    Tendsto (PositivePartialSum (fun n => min (a n) 0)) atTop atBot := by
  refine ⟨NonnegativeDivergentSeriesAtTop _ (fun n => le_max_right _ _) (ConditionalPositivePartDivergent a h),?_⟩
  have ht := tendsto_neg_atTop_atBot.comp (NonnegativeDivergentSeriesAtTop _ (fun n => le_max_right _ _)
    (ConditionalPositivePartDivergent _ (NegatedConditionalSeries a h)))
  have he : (fun n => -PositivePartialSum (fun k => max (-a k) 0) n)=
      PositivePartialSum (fun k => min (a k) 0) := by
    funext n
    simp only [PositivePartialSum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rcases le_total 0 (a k.succPNat) with hk|hk
    · rw [max_eq_right (neg_nonpos.mpr hk),min_eq_right hk,neg_zero]
    · rw [max_eq_left (neg_nonneg.mpr hk),min_eq_left hk,neg_neg]
  change Tendsto (fun n => -PositivePartialSum (fun k => max (-a k) 0) n) atTop atBot at ht
  rw [he] at ht
  exact ht
abbrev ConditionalSeriesPositiveAndNegativePartsAreUnbounded := theorem_P095L065

theorem theorem_P095L061 : Tendsto (PositivePartialSum (fun n : ℕ+ => -1/(2*(n:ℝ)))) atTop atBot := by
  have ht := theorem_P070L182.const_mul_atTop_of_neg (by norm_num : (-1/2:ℝ)<0)
  have he : (fun n : ℕ+ => (-1/2)*PositivePartialSum (fun k => 1/(k:ℝ)) n)=
      PositivePartialSum (fun k : ℕ+ => -1/(2*(k:ℝ))) := by
    funext n
    simp only [PositivePartialSum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he] at ht
  exact ht
abbrev NegativeHarmonicTermsDivergeToNegativeInfinity := theorem_P095L061

theorem theorem_P095L063 : Tendsto (PositivePartialSum (fun n : ℕ+ => 1/(2*(n:ℝ)-1))) atTop atTop := by
  have hn (n : ℕ+) : (1:ℝ)≤(n:ℝ) := by exact_mod_cast n.pos
  apply NonnegativeDivergentSeriesAtTop _ (fun n => le_of_lt (one_div_pos.mpr (by linarith [hn n])))
  apply theorem_2_7_4_ii (fun n : ℕ+ => (1/2)/(n:ℝ)) _ (fun n => by positivity)
  · intro n
    have he : (1/2)/(n:ℝ)=1/(2*(n:ℝ)) := by ring
    rw [he]
    exact one_div_le_one_div_of_le (by linarith [hn n]) (by linarith)
  · exact ScaledHarmonicDivergent (1/2) (by norm_num)
abbrev PositiveOddHarmonicTermsDivergeToInfinity := theorem_P095L063

end Abbott.UnderstandingAnalysis.Chapter02
