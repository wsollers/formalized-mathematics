import Tao.Analysis2.Chapter04.ArctangentSeries
import Tao.Analysis2.Chapter04.OddReciprocals
import Tao.Analysis2.Chapter04.AbelLimit

/-! Exercise 4.7.9, PDF 105. Use Abel’s theorem at x² as x
approaches one from the left. Multiplication by x restores the odd
powers of the arctangent expansion. -/

namespace Tao.Analysis2.Chapter04

open Filter Set Topology

theorem exercise_4_7_9_abel : NumericalSeriesSumsTo oddCoefficient (arctangent 1) := by
  obtain ⟨L, converges⟩ := exercise_4_7_9_alternating
  haveI := right_nhdsWithin_Ioo_neBot (show (0 : ℝ) < 1 by norm_num)
  have approaches := (tendsto_id (x := 𝓝 (1 : ℝ))).mono_left
    (nhdsWithin_le_nhds (s := Ioo (0 : ℝ) 1))
  have squares : Tendsto (fun x : ℝ => x^2) (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝[Ioo (-1 : ℝ) 1] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using approaches.pow 2
    · filter_upwards [self_mem_nhdsWithin] with x inside
      exact ⟨by nlinarith [sq_nonneg x], by nlinarith [inside.1, inside.2]⟩
  have abel := ((p087_l60 converges).comp squares).mul approaches
  rw [mul_one] at abel
  have endpoint : Tendsto arctangent (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 L) := by
    apply abel.congr'
    filter_upwards [self_mem_nhdsWithin] with x inside
    have unit : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [inside.1], inside.2⟩
    have interior := abelInteriorSum converges (y := x^2)
      (by rw [abs_of_nonneg (sq_nonneg x)]; nlinarith [inside.1, inside.2])
    have scaled : NumericalSeriesSumsTo (fun n => oddCoefficient n * x^(2*n+1))
        (PowerSeriesSum 0 oddCoefficient (x^2) * x) := by
      apply (interior.mul_const x).congr
      intro N
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      change terms 0 oddCoefficient (x^2) n * x = oddCoefficient n * x^(2*n+1)
      rw [terms, PowerTerm, definition_4_1_1, sub_zero, pow_succ x (2*n), ← pow_mul, mul_assoc]
    exact tendsto_nhds_unique scaled (exercise_4_7_9_series unit)
  have continuous := (arctangentContinuous.tendsto 1).mono_left
    (nhdsWithin_le_nhds (s := Ioo (0 : ℝ) 1))
  rwa [← tendsto_nhds_unique endpoint continuous]

abbrev ArctangentEndpointByAbel := exercise_4_7_9_abel

/-- Take the limit of the partial sums in their prescribed order.
The alternating test gives its existence. -/
noncomputable def alternatingOddSum : ℝ := exercise_4_7_9_alternating.choose

theorem exercise_4_7_9 : NumericalSeriesSumsTo oddCoefficient (firstSineZero/4) ∧
    firstSineZero = 4 * alternatingOddSum := by
  have endpoint := exercise_4_7_9_abel
  rw [exercise_4_7_9_quarter] at endpoint
  have sum : NumericalSeriesSumsTo oddCoefficient alternatingOddSum :=
    exercise_4_7_9_alternating.choose_spec
  refine ⟨endpoint, ?_⟩
  rw [tendsto_nhds_unique sum endpoint]
  ring

abbrev LeibnizSeriesForPi := exercise_4_7_9

/-- The other displayed form in Exercise 4.7.9 puts the factor four
inside each finite sum, giving 4 − 4/3 + 4/5 − 4/7 + ⋯. -/
theorem scaledLeibnizSeriesForPi :
    NumericalSeriesSumsTo (fun n => 4 * oddCoefficient n) firstSineZero := by
  have scaled := exercise_4_7_9.1.const_mul 4
  rw [show 4 * (firstSineZero / 4) = firstSineZero by ring] at scaled
  simpa only [Finset.mul_sum] using scaled

end Tao.Analysis2.Chapter04
