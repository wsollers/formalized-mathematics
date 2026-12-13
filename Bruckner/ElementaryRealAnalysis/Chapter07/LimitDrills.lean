import Bruckner.ElementaryRealAnalysis.Chapter07.MeanApplicationsLimits
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! §7.11, Exercises 1 and 4. The derivative at the filled-in point is
computed twice: first by a slope limit, then by a limit of derivatives. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set Real
open scoped Topology

noncomputable section

private theorem puncturedValue {a L : ℝ} {f : ℝ → ℝ} (hc : ContinuousAt f a)
    (he : f a = L) : Tendsto f (𝓝[≠] a) (𝓝 L) := by
  rw [← he]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

private theorem quotientStep {a L : ℝ} {f g : ℝ → ℝ} (F G : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (F x) x) (hg : ∀ x, HasDerivAt g (G x) x)
    (hf₀ : f a = 0) (hg₀ : g a = 0) (hne : ∀ᶠ x in 𝓝[≠] a, G x ≠ 0)
    (hl : Tendsto (fun x => F x / G x) (𝓝[≠] a) (𝓝 L)) :
    Tendsto (fun x => f x / g x) (𝓝[≠] a) (𝓝 L) :=
  HasDerivAt.lhopital_zero_nhdsNE (f' := F) (g' := G)
    (Eventually.of_forall hf) (Eventually.of_forall hg) hne
    (puncturedValue (hf a).continuousAt hf₀) (puncturedValue (hg a).continuousAt hg₀) hl

private theorem quotientLastStep {a L : ℝ} {f g : ℝ → ℝ} (F G : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (F x) x) (hg : ∀ x, HasDerivAt g (G x) x)
    (hf₀ : f a = 0) (hg₀ : g a = 0) (hF : ContinuousAt F a) (hG : ContinuousAt G a)
    (hne : G a ≠ 0) (he : F a / G a = L) :
    Tendsto (fun x => f x / g x) (𝓝[≠] a) (𝓝 L) :=
  quotientStep F G hf hg hf₀ hg₀
    ((hG.eventually_ne hne).filter_mono nhdsWithin_le_nhds)
    (puncturedValue (hF.div hG hne) he)

private def powerGap (x : ℝ) := (3 : ℝ) ^ x - (2 : ℝ) ^ x
private def gapRate (x : ℝ) := log 3 * (3 : ℝ) ^ x - log 2 * (2 : ℝ) ^ x
private def gapAcceleration (x : ℝ) :=
  log 3 ^ 2 * (3 : ℝ) ^ x - log 2 ^ 2 * (2 : ℝ) ^ x

private theorem powerGap_deriv (x : ℝ) : HasDerivAt powerGap (gapRate x) x := by
  have h₃ := (hasDerivAt_id' x).const_rpow (show (0 : ℝ) < 3 by norm_num)
  have h₂ := (hasDerivAt_id' x).const_rpow (show (0 : ℝ) < 2 by norm_num)
  unfold powerGap gapRate
  simpa only [mul_one] using h₃.fun_sub h₂

private theorem gapRate_deriv (x : ℝ) : HasDerivAt gapRate (gapAcceleration x) x := by
  have h₃ := (hasDerivAt_id' x).const_rpow (show (0 : ℝ) < 3 by norm_num)
  have h₂ := (hasDerivAt_id' x).const_rpow (show (0 : ℝ) < 2 by norm_num)
  refine ((h₃.const_mul (log 3)).fun_sub (h₂.const_mul (log 2))).congr_deriv ?_
  unfold gapAcceleration
  ring

private theorem acceleration_continuous : ContinuousAt gapAcceleration 0 := by
  have h₃ := Real.continuousAt_const_rpow (b := 0) (show (3 : ℝ) ≠ 0 by norm_num)
  have h₂ := Real.continuousAt_const_rpow (b := 0) (show (2 : ℝ) ≠ 0 by norm_num)
  unfold gapAcceleration
  exact (continuousAt_const.mul h₃).sub (continuousAt_const.mul h₂)

private theorem gapRate_zero : gapRate 0 = log (3 / 2) := by
  rw [Real.log_div (show (3 : ℝ) ≠ 0 by norm_num) (show (2 : ℝ) ≠ 0 by norm_num)]
  simp [gapRate]

def exercise_7_11_1_function (c x : ℝ) : ℝ :=
  if x = 0 then c else ((3 : ℝ) ^ x - (2 : ℝ) ^ x) / x

abbrev FilledPowerDifferenceQuotient := exercise_7_11_1_function

private theorem filled_deriv {x : ℝ} (c : ℝ) (hx : x ≠ 0) :
    HasDerivAt (FilledPowerDifferenceQuotient c)
      ((gapRate x * x - powerGap x) / x ^ 2) x := by
  have h : HasDerivAt (fun y => powerGap y / y)
      ((gapRate x * x - powerGap x) / x ^ 2) x := by
    simpa only [mul_one] using (powerGap_deriv x).fun_div (hasDerivAt_id' x) hx
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  simp only [FilledPowerDifferenceQuotient, exercise_7_11_1_function, powerGap,
    if_neg (show y ≠ 0 from hy)]

theorem exercise_7_11_1_a (c : ℝ) :
    Continuous (FilledPowerDifferenceQuotient c) ↔ c = log (3 / 2) := by
  have h : Tendsto (fun x => powerGap x / x) (𝓝[≠] 0) (𝓝 (log (3 / 2))) := by
    refine quotientLastStep gapRate (fun _ => 1) powerGap_deriv (fun x => hasDerivAt_id' x)
      (by simp [powerGap]) rfl (gapRate_deriv 0).continuousAt continuousAt_const one_ne_zero ?_
    exact (div_one _).trans gapRate_zero
  have hl : Tendsto (FilledPowerDifferenceQuotient c) (𝓝[≠] 0) (𝓝 (log (3 / 2))) := by
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [FilledPowerDifferenceQuotient, exercise_7_11_1_function, powerGap,
      if_neg (show x ≠ 0 from hx)]
  constructor
  · intro hc
    have he := tendsto_nhds_unique (puncturedValue (hc.continuousAt (x := 0)) rfl) hl
    simpa [FilledPowerDifferenceQuotient, exercise_7_11_1_function] using he
  · intro he
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      rw [continuousAt_iff_punctured_nhds]
      have hc : FilledPowerDifferenceQuotient c 0 = log (3 / 2) := by
        simp [FilledPowerDifferenceQuotient, exercise_7_11_1_function, he]
      rwa [hc]
    exact (filled_deriv c hx).continuousAt

abbrev UniqueContinuousPowerQuotientFill := exercise_7_11_1_a

theorem exercise_7_11_1_b :
    HasDerivAt (FilledPowerDifferenceQuotient (log (3 / 2)))
      ((log 3 ^ 2 - log 2 ^ 2) / 2) 0 := by
  have h₁ : Tendsto (fun x => (gapRate x - log (3 / 2)) / (2 * x)) (𝓝[≠] 0)
      (𝓝 ((log 3 ^ 2 - log 2 ^ 2) / 2)) := by
    refine quotientLastStep gapAcceleration (fun _ => 2)
      (fun x => (gapRate_deriv x).sub_const (log (3 / 2))) (fun x => ?_)
      (sub_eq_zero.mpr gapRate_zero) (mul_zero _) acceleration_continuous
      continuousAt_const two_ne_zero ?_
    · simpa only [mul_one] using (hasDerivAt_id' x).const_mul 2
    · simp [gapAcceleration]
  have h₂ : Tendsto (fun x => (powerGap x - log (3 / 2) * x) / x ^ 2) (𝓝[≠] 0)
      (𝓝 ((log 3 ^ 2 - log 2 ^ 2) / 2)) := by
    refine quotientStep (fun x => gapRate x - log (3 / 2)) (fun x => 2 * x)
      (fun x => ?_) (fun x => ?_) (by simp [powerGap]) (by norm_num) ?_ h₁
    · simpa only [mul_one] using
        (powerGap_deriv x).fun_sub ((hasDerivAt_id' x).const_mul (log (3 / 2)))
    · simpa using (hasDerivAt_id' x).fun_pow 2
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_ne_zero two_ne_zero (show x ≠ 0 from hx)
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine h₂.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x ≠ 0 at hx
  rw [slope_def_field]
  simp only [FilledPowerDifferenceQuotient, exercise_7_11_1_function, powerGap,
    if_neg hx, if_true, if_pos rfl, sub_zero]
  field_simp <;> ring

abbrev FilledPowerQuotientDerivativeBySlopes := exercise_7_11_1_b

theorem note_213 {L : ℝ}
    (hl : Tendsto (deriv (FilledPowerDifferenceQuotient (log (3 / 2)))) (𝓝[≠] 0) (𝓝 L)) :
    HasDerivAt (FilledPowerDifferenceQuotient (log (3 / 2))) L 0 := by
  refine exercise_7_6_14 ((exercise_7_11_1_a _).mpr rfl) ?_ hl
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (filled_deriv _ hx).differentiableAt

abbrev FilledPowerQuotientDerivativeFromAnySlopeLimit := @note_213

theorem exercise_7_11_1_c :
    (∀ x : ℝ, x ≠ 0 → HasDerivAt (FilledPowerDifferenceQuotient (log (3 / 2)))
      (((log 3 * (3 : ℝ) ^ x - log 2 * (2 : ℝ) ^ x) * x -
        ((3 : ℝ) ^ x - (2 : ℝ) ^ x)) / x ^ 2) x) ∧
    Tendsto (deriv (FilledPowerDifferenceQuotient (log (3 / 2)))) (𝓝[≠] 0)
      (𝓝 ((log 3 ^ 2 - log 2 ^ 2) / 2)) ∧
    HasDerivAt (FilledPowerDifferenceQuotient (log (3 / 2)))
      ((log 3 ^ 2 - log 2 ^ 2) / 2) 0 := by
  have h : Tendsto (fun x => (gapRate x * x - powerGap x) / x ^ 2) (𝓝[≠] 0)
      (𝓝 ((log 3 ^ 2 - log 2 ^ 2) / 2)) := by
    refine quotientStep (fun x => gapAcceleration x * x) (fun x => 2 * x)
      (fun x => ?_) (fun x => ?_) (by simp [powerGap]) (by norm_num) ?_ ?_
    · refine (((gapRate_deriv x).fun_mul (hasDerivAt_id' x)).fun_sub
        (powerGap_deriv x)).congr_deriv ?_
      ring
    · simpa using (hasDerivAt_id' x).fun_pow 2
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_ne_zero two_ne_zero (show x ≠ 0 from hx)
    · have ht : Tendsto (fun x => gapAcceleration x / 2) (𝓝[≠] 0)
          (𝓝 ((log 3 ^ 2 - log 2 ^ 2) / 2)) :=
        puncturedValue (acceleration_continuous.div continuousAt_const two_ne_zero)
          (by simp [gapAcceleration])
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (mul_div_mul_right _ _ (show x ≠ 0 from hx)).symm
  have hl : Tendsto (deriv (FilledPowerDifferenceQuotient (log (3 / 2)))) (𝓝[≠] 0)
      (𝓝 ((log 3 ^ 2 - log 2 ^ 2) / 2)) := by
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (filled_deriv _ hx).deriv.symm
  exact ⟨fun _ hx => filled_deriv _ hx, hl, note_213 hl⟩

abbrev FilledPowerQuotientDerivativeByQuotientRule := exercise_7_11_1_c

theorem exercise_7_11_4_a :
    Tendsto (fun x : ℝ => (exp x - cos x) / x) (𝓝[≠] 0) (𝓝 1) := by
  refine quotientLastStep (fun x => exp x - -sin x) (fun _ => 1)
    (fun x => (Real.hasDerivAt_exp x).fun_sub (Real.hasDerivAt_cos x))
    (fun x => hasDerivAt_id' x) (by simp) rfl
    (Real.continuous_exp.continuousAt.sub Real.continuous_sin.continuousAt.neg)
    continuousAt_const one_ne_zero (by simp)

abbrev ExponentialMinusCosineOverArgument := exercise_7_11_4_a

theorem exercise_7_11_4_b :
    Tendsto (fun t : ℝ => (sin t - t) / t ^ 3) (𝓝[≠] 0) (𝓝 (-1 / 6)) := by
  have h₁ : Tendsto (fun t : ℝ => -sin t / (6 * t)) (𝓝[≠] 0) (𝓝 (-1 / 6)) := by
    refine quotientLastStep (fun t => -cos t) (fun _ => 6)
      (fun t => (Real.hasDerivAt_sin t).fun_neg) (fun t => ?_) (by simp) (by simp)
      Real.continuous_cos.continuousAt.neg continuousAt_const (by norm_num) (by simp)
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul 6
  have h₂ : Tendsto (fun t : ℝ => (cos t - 1) / (3 * t ^ 2)) (𝓝[≠] 0) (𝓝 (-1 / 6)) := by
    refine quotientStep (fun t => -sin t) (fun t => 6 * t)
      (fun t => (Real.hasDerivAt_cos t).sub_const 1) (fun t => ?_) (by simp) (by simp) ?_ h₁
    · refine (((hasDerivAt_id' t).fun_pow 2).const_mul 3).congr_deriv ?_
      norm_num <;> ring
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero (by norm_num) (show t ≠ 0 from ht)
  refine quotientStep (fun t => cos t - 1) (fun t => 3 * t ^ 2)
    (fun t => (Real.hasDerivAt_sin t).fun_sub (hasDerivAt_id' t)) (fun t => ?_)
    (by simp) (by simp) ?_ h₂
  · simpa using (hasDerivAt_id' t).fun_pow 3
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (show t ≠ 0 from ht))

abbrev SineMinusArgumentOverCube := exercise_7_11_4_b

theorem exercise_7_11_4_c :
    Tendsto (fun u : ℝ => (u ^ 5 + 5 * u - 6) / (2 * u ^ 5 + 8 * u - 10))
      (𝓝[≠] 1) (𝓝 (5 / 9)) := by
  refine quotientLastStep (fun u => 5 * u ^ 4 + 5) (fun u => 10 * u ^ 4 + 8)
    (fun u => ?_) (fun u => ?_) (by norm_num) (by norm_num)
    (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
  · have hu := hasDerivAt_id' u
    refine (((hu.fun_pow 5).fun_add (hu.const_mul 5)).sub_const 6).congr_deriv ?_
    norm_num
  · have hu := hasDerivAt_id' u
    refine ((((hu.fun_pow 5).const_mul 2).fun_add (hu.const_mul 8)).sub_const 10).congr_deriv ?_
    norm_num <;> ring

abbrev RatioOfQuinticsAtOne := exercise_7_11_4_c

end
end Bruckner.ElementaryRealAnalysis.Chapter07
