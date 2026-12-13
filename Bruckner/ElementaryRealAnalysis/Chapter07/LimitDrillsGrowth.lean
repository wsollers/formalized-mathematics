import Bruckner.ElementaryRealAnalysis.Chapter05.LimitExtremesExamples
import Bruckner.ElementaryRealAnalysis.Chapter07.LHopitalInfinity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! §7.11, Exercises 8–10. The numerator in Exercise 10 oscillates
without bound, while both quotients in Theorem 7.42 tend to zero. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set Real
open scoped Topology

noncomputable section

theorem exercise_7_11_8_a :
    Tendsto (fun x : ℝ => x ^ 3 / exp x) atTop (𝓝 0) := by
  simpa only [Real.exp_neg, div_eq_mul_inv] using
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3

abbrev CubeOverExponentialAtInfinity := exercise_7_11_8_a

theorem exercise_7_11_8_b :
    Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero

abbrev LogarithmOverArgumentAtInfinity := exercise_7_11_8_b

theorem exercise_7_11_8_c :
    Tendsto (fun x : ℝ => x * log x) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.rpow_one, mul_comm] using
    tendsto_log_mul_rpow_nhdsGT_zero (show (0 : ℝ) < 1 from zero_lt_one)

abbrev ArgumentTimesLogarithmAtZeroFromRight := exercise_7_11_8_c

theorem exercise_7_11_8_d :
    Tendsto (fun x : ℝ => x ^ x) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => exp (x * log x)) (𝓝[>] 0) (𝓝 1) :=
    Real.tendsto_exp_nhds_zero_nhds_one.comp exercise_7_11_8_c
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.rpow_def_of_pos (mem_Ioi.mp hx), mul_comm]

abbrev SelfPowerAtZeroFromRight := exercise_7_11_8_d

theorem exercise_7_11_9 {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ => log x / x ^ p) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => x ^ p / exp x) atTop (𝓝 0) :=
  ⟨(isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero,
    (isLittleO_rpow_exp_atTop p).tendsto_div_nhds_zero⟩

abbrev LogarithmPowerAndExponentialGrowthRates := @exercise_7_11_9

def exercise_7_11_10_function (x : ℝ) : ℝ := x * sin x
abbrev LinearlyAmplifiedSine := exercise_7_11_10_function

private theorem amplified_deriv (x : ℝ) :
    HasDerivAt LinearlyAmplifiedSine (sin x + x * cos x) x := by
  unfold LinearlyAmplifiedSine exercise_7_11_10_function
  simpa only [one_mul] using (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_sin x)

open Chapter05.LimitExtremes

private def trough (n : ℕ) : ℝ := -(π / 2) + n * (2 * π)

private theorem trough_atTop : Tendsto trough atTop atTop :=
  tendsto_atTop_add_const_left _ (-(π / 2))
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (mul_pos zero_lt_two pi_pos))

private theorem trough_sine (n : ℕ) : sin (trough n) = -1 := by
  rw [trough, sin_add_nat_mul_two_pi, sin_neg, sin_pi_div_two]

theorem exercise_7_11_10 :
    (∀ x, HasDerivAt LinearlyAmplifiedSine (sin x + x * cos x) x) ∧
    (∀ x, HasDerivAt exp (exp x) x ∧ deriv exp x ≠ 0) ∧
    Tendsto exp atTop atTop ∧
    limsup (fun x => (LinearlyAmplifiedSine x : EReal)) atTop = ⊤ ∧
    liminf (fun x => (LinearlyAmplifiedSine x : EReal)) atTop = ⊥ ∧
    Tendsto (fun x => deriv LinearlyAmplifiedSine x / deriv exp x) atTop (𝓝 0) ∧
    Tendsto (fun x => LinearlyAmplifiedSine x / exp x) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x / exp x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using (exercise_7_11_9 zero_lt_one).2
  have bound (f : ℝ → ℝ) (hf : ∀ x, |f x| ≤ 1) :
      Tendsto (fun x => x * f x / exp x) atTop (𝓝 0) := by
    refine (bdd_le_mul_tendsto_zero' 1 (Eventually.of_forall hf) ht).congr' ?_
    exact Eventually.of_forall fun x => by dsimp only; rw [← mul_div_assoc, mul_comm (f x) x]
  have hn (x : ℝ) : deriv exp x ≠ 0 := by
    rw [(Real.hasDerivAt_exp x).deriv]
    exact Real.exp_ne_zero _
  have hd : Tendsto (fun x => deriv LinearlyAmplifiedSine x / deriv exp x) atTop (𝓝 0) := by
    have hs : Tendsto (fun x => sin x / exp x) atTop (𝓝 0) :=
      tendsto_bdd_div_atTop_nhds_zero (Eventually.of_forall neg_one_le_sin)
        (Eventually.of_forall sin_le_one) Real.tendsto_exp_atTop
    have h := hs.add (bound cos abs_cos_le_one)
    rw [zero_add] at h
    refine h.congr' ?_
    exact Eventually.of_forall fun x => by
      dsimp only
      rw [(amplified_deriv x).deriv, (Real.hasDerivAt_exp x).deriv, add_div]
  refine ⟨amplified_deriv, fun x => ⟨Real.hasDerivAt_exp x, hn x⟩, Real.tendsto_exp_atTop,
    ?_, ?_, hd, ?_⟩
  · have hu : Tendsto ((fun x => (LinearlyAmplifiedSine x : EReal)) ∘ peak)
        atTop (𝓝 ⊤) := by
      simp only [Function.comp_def, LinearlyAmplifiedSine, exercise_7_11_10_function,
        peak_sine, mul_one]
      exact EReal.tendsto_coe_nhds_top_iff.mpr peak_atTop
    exact top_le_iff.mp (MapClusterPt.of_comp peak_atTop hu.mapClusterPt).le_limsup
  · have hv : Tendsto ((fun x => (LinearlyAmplifiedSine x : EReal)) ∘ trough)
        atTop (𝓝 ⊥) := by
      simp only [Function.comp_def, LinearlyAmplifiedSine, exercise_7_11_10_function,
        trough_sine, mul_neg_one]
      exact EReal.tendsto_coe_nhds_bot_iff.mpr (tendsto_neg_atTop_atBot.comp trough_atTop)
    exact le_bot_iff.mp (MapClusterPt.of_comp trough_atTop hv.mapClusterPt).liminf_le
  · exact p484_l33 (f' := deriv LinearlyAmplifiedSine) (g' := deriv exp)
      (Eventually.of_forall fun x => (amplified_deriv x).differentiableAt.hasDerivAt)
      (Eventually.of_forall fun x => (Real.hasDerivAt_exp x).differentiableAt.hasDerivAt)
      (Eventually.of_forall hn) (.inl Real.tendsto_exp_atTop) (.inl ⟨0, rfl⟩) hd

abbrev OscillatingNumeratorUnderLHopitalAtInfinity := exercise_7_11_10

/-- Contrary to Note 215, even though Theorem 7.42 applies, the numerator
derivative takes both values 1 and -1 arbitrarily far out. -/
theorem note_215_counterexample :
    (¬ ∃ L, Tendsto (deriv LinearlyAmplifiedSine) atTop (𝓝 L)) ∧
    ¬ Tendsto (deriv LinearlyAmplifiedSine) atTop atTop ∧
    ¬ Tendsto (deriv LinearlyAmplifiedSine) atTop atBot := by
  have hu : Tendsto (deriv LinearlyAmplifiedSine ∘ peak) atTop (𝓝 1) := by
    apply tendsto_nhds_of_eventually_eq
    exact Eventually.of_forall fun n => by
      rw [Function.comp_apply, (amplified_deriv _).deriv, peak_sine, peak,
        cos_add_nat_mul_two_pi, cos_pi_div_two, mul_zero, add_zero]
  have hv : Tendsto (deriv LinearlyAmplifiedSine ∘ trough) atTop (𝓝 (-1)) := by
    apply tendsto_nhds_of_eventually_eq
    exact Eventually.of_forall fun n => by
      rw [Function.comp_apply, (amplified_deriv _).deriv, trough_sine, trough,
        cos_add_nat_mul_two_pi, cos_neg, cos_pi_div_two, mul_zero, add_zero]
  refine ⟨?_, fun h => not_tendsto_atTop_of_tendsto_nhds hu (h.comp peak_atTop),
    fun h => not_tendsto_atBot_of_tendsto_nhds hv (h.comp trough_atTop)⟩
  rintro ⟨L, h⟩
  have he := (tendsto_nhds_unique hu (h.comp peak_atTop)).trans
    (tendsto_nhds_unique (h.comp trough_atTop) hv)
  norm_num at he

abbrev AmplifiedSineDerivativeHasNoLimit := note_215_counterexample

/-- What must vanish is the common limit in Theorem 7.42. Even infinite
values are excluded because the denominator is eventually positive. -/
theorem note_215_corrected {f g : ℝ → ℝ} {K : Filter ℝ}
    (hf : ∀ᶠ x in atTop, HasDerivAt f (deriv f x) x)
    (hgd : ∀ᶠ x in atTop, HasDerivAt g (deriv g x) x)
    (hn : ∀ᶠ x in atTop, deriv g x ≠ 0)
    (hg : Tendsto g atTop atTop)
    (hs : limsup (fun x => (f x : EReal)) atTop = ⊤)
    (hi : liminf (fun x => (f x : EReal)) atTop = ⊥)
    (hK : (∃ L : ℝ, K = 𝓝 L) ∨ K = atTop ∨ K = atBot)
    (hd : Tendsto (fun x => deriv f x / deriv g x) atTop K) :
    K = 𝓝 0 ∧ Tendsto (fun x => deriv f x / deriv g x) atTop (𝓝 0) := by
  have hq := p484_l33 (f' := deriv f) (g' := deriv g) hf hgd hn (.inl hg) hK hd
  have noNeg (h : ∀ᶠ x in atTop, f x / g x < 0) : False := by
    have hb : limsup (fun x => (f x : EReal)) atTop ≤ (↑(0 : ℝ) : EReal) := by
      refine limsup_le_of_le (h := ?_)
      filter_upwards [hg.eventually_gt_atTop 0, h] with x hx hneg
      rw [div_lt_iff₀ hx, zero_mul] at hneg
      exact EReal.coe_le_coe_iff.mpr hneg.le
    rw [hs] at hb
    exact (EReal.coe_lt_top 0).not_ge hb
  have noPos (h : ∀ᶠ x in atTop, 0 < f x / g x) : False := by
    have hb : (↑(0 : ℝ) : EReal) ≤ liminf (fun x => (f x : EReal)) atTop := by
      refine le_liminf_of_le (h := ?_)
      filter_upwards [hg.eventually_gt_atTop 0, h] with x hx hpos
      rw [lt_div_iff₀ hx, zero_mul] at hpos
      exact EReal.coe_le_coe_iff.mpr hpos.le
    rw [hi] at hb
    exact (EReal.bot_lt_coe 0).not_ge hb
  rcases hK with ⟨L, rfl⟩ | rfl | rfl
  · rcases lt_trichotomy L 0 with h | rfl | h
    · exact (noNeg (hq.eventually (gt_mem_nhds h))).elim
    · exact ⟨rfl, hd⟩
    · exact (noPos (hq.eventually (lt_mem_nhds h))).elim
  · exact (noPos (hq.eventually_gt_atTop 0)).elim
  · exact (noNeg (hq.eventually_lt_atBot 0)).elim

abbrev OscillationForcesTheCommonQuotientLimitToVanish := @note_215_corrected

end
end Bruckner.ElementaryRealAnalysis.Chapter07
