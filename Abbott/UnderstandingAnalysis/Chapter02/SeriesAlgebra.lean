import Abbott.UnderstandingAnalysis.Chapter02.AbsoluteSeries

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem ConvergentSeriesScale (a : ℕ+ → ℝ) (c : ℝ) (h : ConvergentSeries a) :
    ConvergentSeries (fun n => c*a n) := by
  obtain ⟨L,hL⟩ := h
  exact ⟨c*L,theorem_2_7_1_i a L c hL⟩

theorem ConvergentSeriesScaleIff (a : ℕ+ → ℝ) (c : ℝ) (hc : c ≠ 0) :
    ConvergentSeries (fun n => c*a n) ↔ ConvergentSeries a := by
  constructor
  · intro h
    have hh := ConvergentSeriesScale _ c⁻¹ h
    have he : (fun n => c⁻¹*(c*a n))=a := by funext n; simp [← mul_assoc,hc]
    rw [he] at hh
    exact hh
  · exact ConvergentSeriesScale a c

theorem ConvergentSeriesAdd (a b : ℕ+ → ℝ) (ha : ConvergentSeries a) (hb : ConvergentSeries b) :
    ConvergentSeries (fun n => a n+b n) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  exact ⟨A+B,theorem_2_7_1_ii a b A B hA hB⟩

theorem ConvergentSeriesSub (a b : ℕ+ → ℝ) (ha : ConvergentSeries a) (hb : ConvergentSeries b) :
    ConvergentSeries (fun n => a n-b n) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    ConvergentSeriesAdd a (fun n => (-1)*b n) ha (ConvergentSeriesScale b (-1) hb)

theorem ScaledHarmonicDivergent (c : ℝ) (hc : c ≠ 0) :
    ¬ ConvergentSeries (fun n : ℕ+ => c/(n:ℝ)) := by
  intro h
  have he : (fun n : ℕ+ => c/(n:ℝ)) = fun n : ℕ+ => c*(1/(n:ℝ)) := by
    funext n; ring
  rw [he] at h
  exact example_2_4_5 ((ConvergentSeriesScaleIff _ c hc).1 h)

theorem AbsoluteSeriesTimesBounded (a b : ℕ+ → ℝ) (ha : AbsolutelyConvergentSeries a)
    (hb : BoundedSequence b) : AbsolutelyConvergentSeries (fun n => a n*b n) := by
  obtain ⟨M,hM,hbound⟩ := (definition_2_3_1 b).1 hb
  apply theorem_2_7_4_i _ (fun n => M*|a n|) (fun n => abs_nonneg _)
  · intro n
    rw [abs_mul,mul_comm M]
    exact mul_le_mul_of_nonneg_left (hbound n) (abs_nonneg _)
  · exact ConvergentSeriesScale _ M ha

theorem exercise_2_7_4_c (a b : ℕ+ → ℝ) (ha : ConvergentSeries a)
    (hab : ConvergentSeries (fun n => a n+b n)) : ConvergentSeries b := by
  have hh := ConvergentSeriesSub _ a hab ha
  simpa only [add_sub_cancel_left] using hh
abbrev ConvergentSeriesAndConvergentSumForceOtherSeriesConvergent := exercise_2_7_4_c

theorem exercise_2_7_8_a (a : ℕ+ → ℝ) (ha : AbsolutelyConvergentSeries a) :
    AbsolutelyConvergentSeries (fun n => a n^2) := by
  have hb := theorem_2_3_2 a 0 (theorem_2_7_3 a (theorem_2_7_6 a ha))
  simpa only [pow_two] using AbsoluteSeriesTimesBounded a a ha hb
abbrev AbsolutelyConvergentSeriesHasAbsolutelyConvergentSquares := exercise_2_7_8_a

end Abbott.UnderstandingAnalysis.Chapter02
