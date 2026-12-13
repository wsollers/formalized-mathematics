import Bruckner.ElementaryRealAnalysis.Chapter03.SpecialSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Exercise 3.4.26. The improper limit uses finite intervals, with a removable
endpoint handled by the continuous absolute sinc function. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset MeasureTheory Real
open scoped Topology

private noncomputable def periodStart (k : ℕ) : ℝ := k * (2 * π)

private theorem positiveQuarter (k : ℕ) : 0 < periodStart k + π / 4 := by
  unfold periodStart
  positivity

private theorem sincIntegral {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, |sin x| / x) = ∫ x in a..b, |sinc x| := by
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro x hx
  have h := ha.trans_lt hx.1
  dsimp only
  rw [sinc_of_ne_zero h.ne', abs_div, abs_of_pos h]

private theorem centralSineBound (k : ℕ) (x : ℝ)
    (hx : x ∈ Set.Icc (periodStart k + π / 4) (periodStart k + 3 * π / 4)) :
    1 / √2 ≤ |sin x| := by
  let y := x - periodStart k
  have hlo : π / 4 ≤ y := by unfold y; linarith [hx.1]
  have hhi : y ≤ 3 * π / 4 := by unfold y; linarith [hx.2]
  have hs : sin y = sin x := sin_sub_nat_mul_two_pi x k
  rw [← hs, ← Real.sqrt_div_self', ← sin_pi_div_four]
  apply le_trans _ (le_abs_self _)
  rcases le_total y (π / 2) with h | h
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h hlo
  · rw [← sin_pi_sub y]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith) (by linarith)

private theorem reciprocalIntegrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => 1 / x) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  exact continuousOn_const.div continuousOn_id fun x hx => (ha.trans_le hx.1).ne'

theorem note_3_4_26 (k : ℕ) :
    let a := (k : ℝ) * (2 * π) + π / 4
    let b := (k : ℝ) * (2 * π) + 3 * π / 4
    1 / √2 * (∫ x in a..b, 1 / x) ≤ ∫ x in a..b, |sin x| / x := by
  let a := periodStart k + π / 4
  let b := periodStart k + 3 * π / 4
  have ha : 0 < a := positiveQuarter k
  have hab : a ≤ b := by unfold a b; linarith [pi_pos]
  change 1 / √2 * (∫ x in a..b, 1 / x) ≤ ∫ x in a..b, |sin x| / x
  rw [sincIntegral ha.le hab, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab
    ((reciprocalIntegrable ha hab).const_mul _) (continuous_sinc.abs.intervalIntegrable a b)
  intro x hx
  have h := ha.trans_le hx.1
  rw [sinc_of_ne_zero h.ne', abs_div, abs_of_pos h, mul_one_div]
  exact div_le_div_of_nonneg_right (centralSineBound k x hx) h.le

abbrev CentralHalfWaveIntegralLowerBound := note_3_4_26

private theorem wholePeriodBound (k : ℕ) :
    (1 / √2 / 4) * HarmonicTerm k ≤
      ∫ x in periodStart k..periodStart (k + 1), |sinc x| := by
  let a := periodStart k + π / 4
  let b := periodStart k + 3 * π / 4
  let d := periodStart (k + 1)
  have ha : 0 < a := positiveQuarter k
  have hab : a ≤ b := by unfold a b; linarith [pi_pos]
  have hbd : b ≤ d := by
    simp only [b, d, periodStart, Nat.cast_succ]
    linarith [pi_pos]
  have hc : periodStart k ≤ a := le_add_of_nonneg_right (by positivity)
  calc
    _ = 1 / √2 * (∫ _x in a..b, 1 / d) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      simp only [a, b, d, periodStart, Nat.cast_succ, HarmonicTerm, p147_l14]
      have hπ := pi_pos
      field_simp
      ring
    _ ≤ 1 / √2 * (∫ x in a..b, 1 / x) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (reciprocalIntegrable ha hab) fun _ hx =>
          one_div_le_one_div_of_le (ha.trans_le hx.1) (hx.2.trans hbd)
    _ ≤ ∫ x in a..b, |sin x| / x := note_3_4_26 k
    _ = ∫ x in a..b, |sinc x| := sincIntegral ha.le hab
    _ ≤ _ := intervalIntegral.integral_mono_interval hc hab hbd
      (Eventually.of_forall fun x => abs_nonneg (sinc x))
      (continuous_sinc.abs.intervalIntegrable _ _)

theorem exercise_3_4_26 :
    Tendsto (fun X : ℝ => ∫ x in (0 : ℝ)..X, |sin x| / x) atTop atTop := by
  let F (X : ℝ) := ∫ x in (0 : ℝ)..X, |sinc x|
  have hm : Monotone F := by
    intro x y hxy
    unfold F
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (continuous_sinc.abs.intervalIntegrable 0 x)
      (continuous_sinc.abs.intervalIntegrable x y)]
    exact le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg_of_forall hxy fun x => abs_nonneg (sinc x))
  have h (n : ℕ) : (1 / √2 / 4) * (∑ k ∈ range n, HarmonicTerm k) ≤ F (periodStart n) := by
    induction n with
    | zero => simp [F, periodStart]
    | succ n ih =>
      rw [sum_range_succ, mul_add]
      refine (add_le_add ih (wholePeriodBound n)).trans_eq ?_
      exact intervalIntegral.integral_add_adjacent_intervals
        (continuous_sinc.abs.intervalIntegrable 0 (periodStart n))
        (continuous_sinc.abs.intervalIntegrable (periodStart n) (periodStart (n + 1)))
  have ht : Tendsto F atTop atTop := by
    apply tendsto_atTop_of_monotone_of_subseq hm (φ := periodStart) (l := atTop)
    exact tendsto_atTop_mono h (p147_l17.2.2.const_mul_atTop (by positivity))
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
  exact (sincIntegral le_rfl hX).symm

abbrev AbsoluteSineImproperIntegralDiverges := exercise_3_4_26

end Bruckner.ElementaryRealAnalysis.Chapter03
