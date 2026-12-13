import Bruckner.ElementaryRealAnalysis.Chapter08.InfiniteImproperExamples
import Bruckner.ElementaryRealAnalysis.Chapter03.SpecialSeriesIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! §8.5. Sampling an oscillatory derivative can give a constant sequence.
For the sine integral we instead separate a derivative and a remainder
bounded by the reciprocal square. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Filter Real
open scoped Topology
noncomputable section

private def wave (x : ℝ) : ℝ := sin (x ^ 2 * (2 * π)) / x

private def slope (x : ℝ) : ℝ :=
  4 * π * cos (x ^ 2 * (2 * π)) - sin (x ^ 2 * (2 * π)) / x ^ 2

private lemma slopeIntegral : HasCauchyTailIntegral slope 1 0 := by
  have hc : ContinuousOn slope (Ici 1) := by
    unfold slope
    refine ContinuousOn.sub (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    exact fun x hx => pow_ne_zero _ (zero_lt_one.trans_le hx).ne'
  have hd (x : ℝ) (hx : x ∈ Ici (1 : ℝ)) :
      HasDerivWithinAt wave (slope x) (Ici 1) x := by
    have hx' : x ≠ 0 := (zero_lt_one.trans_le hx).ne'
    apply HasDerivAt.hasDerivWithinAt
    refine ((((hasDerivAt_pow 2 x).mul_const (2 * π)).sin).fun_div
      (hasDerivAt_id' x) hx').congr_deriv ?_
    norm_num [slope]
    <;> field_simp
    <;> ring
  have ht : Tendsto wave atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (Eventually.of_forall fun x : ℝ => neg_one_le_sin (x ^ 2 * (2 * π)))
      (Eventually.of_forall fun x : ℝ => sin_le_one (x ^ 2 * (2 * π))) tendsto_id
  simpa only [show wave 1 = 0 by simp [wave, sin_two_pi], sub_zero] using
    Tail.ofPrimitive hc hd ht

private lemma slopeSample (n : ℕ) : slope (1 + (n : ℝ)) = 4 * π := by
  let k := (1 + n) ^ 2
  have hk : (1 + (n : ℝ)) ^ 2 = (k : ℝ) := by simp [k]
  have hs : sin ((k : ℝ) * (2 * π)) = 0 := by
    simpa only [zero_add, sin_zero] using sin_add_nat_mul_two_pi 0 k
  rw [slope, hk, hs, cos_nat_mul_two_pi, zero_div, sub_zero, mul_one]

theorem exercise_8_5_6 :
    ∃ f : ℝ → ℝ, HasCauchyTailIntegral f 1 0 ∧ ¬ Tendsto f atTop (𝓝 0) := by
  refine ⟨slope, slopeIntegral, ?_⟩
  intro h
  have ht : Tendsto (fun n : ℕ => 1 + (n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => slope (1 + (n : ℝ))) atTop (𝓝 (4 * π)) :=
    tendsto_const_nhds.congr (fun n => (slopeSample n).symm)
  exact (show 4 * π ≠ 0 by positivity) (tendsto_nhds_unique he (h.comp ht))

abbrev ConvergentTailWithoutVanishingIntegrand := exercise_8_5_6

theorem exercise_8_5_8 :
    ∃ f : ℝ → ℝ, HasCauchyTailIntegral f 1 0 ∧
      ¬ ∃ L, Chapter03.OrderedSum (fun n => f (1 + (n : ℝ))) L := by
  refine ⟨slope, slopeIntegral, ?_⟩
  rintro ⟨L, hL⟩
  have ht := Chapter03.p149_l27 hL
  simp only [slopeSample] at ht
  exact (show 4 * π ≠ 0 by positivity) (tendsto_nhds_unique tendsto_const_nhds ht)

abbrev ConvergentIntegralWithDivergentSamples := exercise_8_5_8

theorem exercise_8_5_9 :
    ∃ f : ℝ → ℝ, ContinuousOn f (Ici 1) ∧ ¬ CauchyTailConverges f 1 ∧
      Chapter03.OrderedSum (fun n => f (1 + (n : ℝ))) 0 := by
  refine ⟨fun x => 4 * π - slope x, continuousOn_const.sub slopeIntegral.1, ?_, ?_⟩
  · rintro ⟨I, hi⟩
    have h : HasCauchyTailIntegral (fun _ => 4 * π) 1 (I + 0) :=
      Tail.congr (Tail.add hi slopeIntegral) (fun x _ => (sub_add_cancel _ _).symm)
    exact (show 4 * π ≠ 0 by positivity)
      ((exercise_8_5_13_constants 1 _).mp ⟨_, h⟩)
  · simp [Chapter03.OrderedSum, Chapter03.definition_3_6, slopeSample, tendsto_const_nhds]

abbrev DivergentIntegralWithConvergentSamples := exercise_8_5_9

theorem note_231 :
    Continuous sinc ∧ sinc 0 = 1 ∧
      ∀ t : ℝ, 0 ≤ t →
        (∫ x in (0 : ℝ)..t, sin x / x) = (∫ x in (0 : ℝ)..t, sinc x) ∧
        (∫ x in (0 : ℝ)..t, |sin x| / x) = ∫ x in (0 : ℝ)..t, |sinc x| := by
  refine ⟨continuous_sinc, sinc_zero, ?_⟩
  intro t ht
  constructor
  · exact intervalIntegral.integral_congr_Ioo_of_le ht
      (fun x hx => (sinc_of_ne_zero hx.1.ne').symm)
  · apply intervalIntegral.integral_congr_Ioo_of_le ht
    intro x hx
    dsimp only
    rw [sinc_of_ne_zero hx.1.ne', abs_div, abs_of_pos hx.1]

abbrev RemovableSineIntegralEndpoint := note_231

private lemma sincTail : CauchyTailConverges sinc 1 := by
  let g := fun x : ℝ => cos x / x ^ 2
  have hg : ContinuousOn g (Ici 1) :=
    continuous_cos.continuousOn.div (continuousOn_id.pow 2)
      fun x hx => pow_ne_zero _ (zero_lt_one.trans_le hx).ne'
  obtain ⟨J, hj⟩ := (p530_l32_comparison hg ⟨1, p529_l06.2⟩ (by
    intro x _
    unfold g
    rw [abs_div, abs_of_nonneg (sq_nonneg x)]
    exact div_le_div_of_nonneg_right (abs_cos_le_one x) (sq_nonneg x))).1
  let F := fun x : ℝ => -cos x / x
  have hd (x : ℝ) (hx : x ∈ Ici (1 : ℝ)) :
      HasDerivWithinAt F (sinc x + g x) (Ici 1) x := by
    have hx' : x ≠ 0 := (zero_lt_one.trans_le hx).ne'
    apply HasDerivAt.hasDerivWithinAt
    refine ((hasDerivAt_cos x).neg.fun_div (hasDerivAt_id' x) hx').congr_deriv ?_
    rw [sinc_of_ne_zero hx']
    simp only [Pi.neg_apply]
    unfold g
    field_simp
    <;> ring
  have ht : Tendsto F atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (Eventually.of_forall fun x : ℝ => neg_le_neg (cos_le_one x))
      (Eventually.of_forall fun x : ℝ => neg_le_neg (neg_one_le_cos x)) tendsto_id
  have hi := Tail.ofPrimitive (continuous_sinc.continuousOn.add hg) hd ht
  exact ⟨_, Tail.congr (Tail.sub hi hj) (fun x _ => (add_sub_cancel_right _ _).symm)⟩

theorem exercise_8_5_10 :
    CauchyTailConverges sinc 0 ∧ ¬ CauchyTailAbsolutelyConverges sinc 0 := by
  obtain ⟨I, hi⟩ := sincTail
  refine ⟨⟨_, (exercise_8_5_13 continuous_sinc.continuousOn zero_le_one).mp hi⟩, ?_⟩
  rintro ⟨_, J, hj⟩
  apply not_tendsto_nhds_of_tendsto_atTop Chapter03.exercise_3_4_26 J
  refine hj.2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (note_231.2.2 t ht).2.symm

abbrev SineIntegralConvergesOnlyConditionally := exercise_8_5_10

theorem exercise_8_5_10_truncations :
    (∃ I : ℝ, Tendsto (fun t => ∫ x in (0 : ℝ)..t, sin x / x) atTop (𝓝 I)) ∧
    Tendsto (fun t => ∫ x in (0 : ℝ)..t, |sin x / x|) atTop atTop := by
  obtain ⟨I, hi⟩ := exercise_8_5_10.1
  refine ⟨⟨I, hi.2.congr' ?_⟩, Chapter03.exercise_3_4_26.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (note_231.2.2 t ht).1.symm
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    apply intervalIntegral.integral_congr_Ioo_of_le ht
    intro x hx
    dsimp only
    rw [abs_div, abs_of_pos hx.1]

abbrev SignedAndAbsoluteSineQuotientLimits := exercise_8_5_10_truncations

end
end Bruckner.ElementaryRealAnalysis.Chapter08
