import Tao.Analysis2.Chapter04.ArctangentSeries
import Tao.Analysis2.Chapter04.AbelTheorem
import Tao.Analysis1.Chapter07.Alternating
import Mathlib.Analysis.Real.Pi.Bounds

/-! Exercise 4.7.9 (PDF 105). Apply the alternating series test,
then Abel's theorem at the squared argument. Bracket the endpoint by
a pair of adjacent partial sums to get the two strict bounds. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Set Topology Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07

def oddReciprocal (n : ℕ) : ℝ := 1 / (2*(n:ℝ)+1)

theorem oddCoefficientSigned : oddCoefficient = signed 0 oddReciprocal := by
  funext n
  simp [oddCoefficient,signed,oddReciprocal,div_eq_mul_inv]

theorem oddReciprocalPositive (n : ℕ) : 0 ≤ oddReciprocal n := by
  unfold oddReciprocal
  positivity

theorem oddReciprocalAntitone : Antitone oddReciprocal := by
  intro n m h
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

theorem exercise_4_7_9_alternating : SeriesConverges oddCoefficient := by
  rw [oddCoefficientSigned]
  apply (proposition_7_2_12 0 oddReciprocalPositive
    (fun i => oddReciprocalAntitone (Nat.le_succ i))).mpr
  have h : Tendsto (fun i : ℕ => 2*i) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by omega) tendsto_id
  have he : oddReciprocal = unitFrac ∘ (fun i : ℕ => 2*i) := by
    funext i
    simp [oddReciprocal,unitFrac]
  rw [he]
  exact proposition_6_1_11.comp h

abbrev AlternatingOddSeriesConverges := exercise_4_7_9_alternating

theorem exercise_4_7_9_abel : SumsTo oddCoefficient (arctangent 1) := by
  obtain ⟨L,hL⟩ := exercise_4_7_9_alternating
  haveI := right_nhdsWithin_Ioo_neBot (show (0:ℝ) < 1 by norm_num)
  have ht : Tendsto (fun x : ℝ => x^2) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝[Ioo (-1:ℝ) 1] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_id (x := 𝓝 (1:ℝ))).mono_left
        (nhdsWithin_le_nhds (s := Ioo (0:ℝ) 1))).pow 2
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact ⟨by nlinarith [sq_nonneg x],by nlinarith [hx.1,hx.2]⟩
  have hs := ((p087_l60 hL).comp ht).mul
    ((tendsto_id (x := 𝓝 (1:ℝ))).mono_left nhdsWithin_le_nhds)
  rw [mul_one] at hs
  have hu : Tendsto arctangent (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 L) := by
    apply hs.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hv : x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1],hx.2⟩
    have hp := abelInteriorSum hL (y := x^2)
      (by rw [abs_of_nonneg (sq_nonneg x)]; nlinarith [hx.1,hx.2])
    have hq := proposition_7_2_14_b hp x
    have he : (fun n => x * terms 0 oddCoefficient (x^2) n) =
        fun n => oddCoefficient n * x^(2*n+1) := by
      funext n
      rw [terms,PowerTerm,definition_4_1_1,sub_zero,pow_succ x (2*n),← pow_mul]
      ring
    rw [he,mul_comm x] at hq
    exact remark_7_2_3 hq (exercise_4_7_9_series hv)
  rwa [← tendsto_nhds_unique hu ((arctangentContinuous.tendsto 1).mono_left nhdsWithin_le_nhds)]

abbrev ArctangentEndpointByAbel := exercise_4_7_9_abel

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
