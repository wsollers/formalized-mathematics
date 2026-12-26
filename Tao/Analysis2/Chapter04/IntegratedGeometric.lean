import Tao.Analysis2.Chapter04.LogarithmLaws
import Tao.Analysis2.Chapter04.ReciprocalExpansion

/-! Theorem 4.5.6(e) and Exercise 4.5.5 (PDF 94–95). Integrate the geometric series
on a closed subinterval of (−1,1) and identify the integral by a primitive. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter

theorem exercise_4_5_5_integrate {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) (hb : b < 1) :
    NumericalSeriesSumsTo (fun n : ℕ => (b^(n+1) - a^(n+1)) / ((n : ℝ) + 1))
      (-seriesLog (1-b) - -seriesLog (1-a)) := by
  have inside : Icc a b ⊆ centered 0 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have geometric := example_4_2_2.1
  obtain ⟨area, integral, sum⟩ := theorem_4_1_6_e hab (fun _ hx => geometric.inside (inside hx))
  have values : EqOn (PowerSeriesSum 0 (fun _ => 1)) reciprocal (Icc a b) :=
    fun t ht => sumOfConvergentTerms (geometric.2.2.2 t (inside ht))
  have positive (t : ℝ) (ht : t ∈ Icc a b) : 0 < 1-t := sub_pos.mpr (ht.2.trans_lt hb)
  have continuous : ContinuousOn reciprocal (Icc a b) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun t ht => (positive t ht).ne')
  have derivative (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun z => -seriesLog (1-z)) (reciprocal t) t := by
    have inner : HasDerivAt (fun z : ℝ => 1-z) (-1) t := (hasDerivAt_id' t).const_sub 1
    have slope := ((theorem_4_5_6_a_derivative (positive t ht)).comp t inner).neg
    simpa only [Function.comp_def, Pi.neg_def, mul_neg_one, neg_neg, reciprocal] using slope
  have primitive : Chapter03.RiemannArea (PowerSeriesSum 0 (fun _ => 1)) a b
      (-seriesLog (1-b) - -seriesLog (1-a)) :=
    areaByPrimitive (F := fun z => -seriesLog (1-z)) hab (continuous.congr values)
      fun t ht => (derivative t ht).congr_deriv (values ht).symm
  rw [integral.lower.unique primitive.lower] at sum
  simpa only [sub_zero, one_mul, Nat.cast_add, Nat.cast_one] using sum

abbrev IntegratedGeometricDifference := @exercise_4_5_5_integrate

theorem theorem_4_5_6_e {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    NumericalSeriesSumsTo (fun n : ℕ => x^(n+1) / ((n : ℝ)+1)) (-seriesLog (1-x)) := by
  rcases le_total 0 x with right | left
  · have forward := exercise_4_5_5_integrate (by norm_num) right hx.2
    simpa [theorem_4_5_6_c.1] using forward
  · have backward := exercise_4_5_5_integrate hx.1 left zero_lt_one
    simpa [NumericalSeriesSumsTo, theorem_4_5_6_c.1, neg_div, Finset.sum_neg_distrib]
      using backward.neg

abbrev LogarithmByGeometricIntegration := @theorem_4_5_6_e

/-- The printed series starts at n = 1. The zero constant coefficient
lets us express it in the same notation as the other power series. -/
def logCoefficients (n : ℕ) : ℝ := (-1 : ℝ)^(n+1) / n

theorem logZeroPrefix (a x : ℝ) : ∑ i ∈ Finset.range 1, terms a logCoefficients x i = 0 := by
  simp [terms, PowerTerm, definition_4_1_1, logCoefficients]

theorem theorem_4_5_6_e_series {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    NumericalSeriesSumsTo (terms 1 logCoefficients x) (seriesLog x) := by
  have inside : 1 - x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have limit := (theorem_4_5_6_e inside).neg
  rw [sub_sub_cancel, neg_neg] at limit
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply limit.congr'
  filter_upwards with n
  rw [Nat.add_comm n 1, Finset.sum_range_add, logZeroPrefix, zero_add,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [terms, PowerTerm, definition_4_1_1, logCoefficients, Nat.add_comm 1 i,
    Nat.cast_add, Nat.cast_one, show 1 - x = -1 * (x - 1) by ring, mul_pow, pow_succ _ (i+1)]
  ring

abbrev LogarithmExpansionAtOne := @theorem_4_5_6_e_series

end

end Tao.Analysis2.Chapter04
