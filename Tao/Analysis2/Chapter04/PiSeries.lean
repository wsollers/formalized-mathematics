import Tao.Analysis2.Chapter04.ArctangentEndpoint
import Tao.Analysis1.Chapter07.Alternating
import Mathlib.Analysis.Real.Pi.Bounds

/-! Exercise 4.7.9 (PDF 105). Apply the alternating series test,
then Abel's theorem at the squared argument. Bracket the endpoint by
a pair of adjacent partial sums to get the two strict bounds. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Set Topology Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07

theorem oddCoefficientSigned : oddCoefficient = signed 0 oddReciprocal := by
  funext n
  simp [oddCoefficient,signed,oddReciprocal,div_eq_mul_inv]

theorem exercise_4_7_9 : SumsTo oddCoefficient (firstSineZero/4) ∧
    firstSineZero = 4 * SeriesValue oddCoefficient exercise_4_7_9_alternating := by
  have h := exercise_4_7_9_abel
  rw [exercise_4_7_9_quarter] at h
  exact ⟨h,by rw [remark_7_2_3 (valueSums _) h]; ring⟩

abbrev LeibnizSeriesForPi := exercise_4_7_9

theorem exercise_4_7_9_bounds : 4 - 4/3 < firstSineZero ∧ firstSineZero < 4 := by
  have ht := exercise_4_7_9.1
  rw [oddCoefficientSigned] at ht
  have hb := p185_l07 (m := 0) oddReciprocalPositive oddReciprocalAntitone 2
    (by norm_num)
  have hl := ge_of_tendsto ht ((eventually_ge_atTop 3).mono fun n hn => (hb n hn).1)
  have hu := le_of_tendsto ht ((eventually_ge_atTop 3).mono fun n hn => (hb n hn).2)
  rw [← oddCoefficientSigned] at hl hu
  norm_num [Prefix,definition_7_2_2_prefix,Finset.sum_range_succ,oddCoefficient,oddReciprocal] at hl hu
  exact ⟨by linarith,by linarith⟩

abbrev StrictPiBounds := exercise_4_7_9_bounds

theorem p105_l44 : 3.1415926 < firstSineZero ∧ firstSineZero < 3.1415927 := by
  rw [firstSineZeroBridge]
  exact ⟨by linarith [Real.pi_gt_d20],by linarith [Real.pi_lt_d20]⟩

abbrev PrintedPiDecimal := p105_l44

end

end Tao.Analysis2.Chapter04
