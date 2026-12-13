import Bruckner.ElementaryRealAnalysis.Chapter08.FiniteImproperRoots
import Mathlib.Tactic.FunProp

/-! Exercises 8.4.3 and 8.4.5. Split before comparing, so all factors
except the one producing the singularity are bounded away from zero.
No singularity is presumed to survive a zero of the numerator. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Filter
open scoped Topology

noncomputable section

variable {f p q : ℝ → ℝ} {a b : ℝ}

private theorem shiftedRoot (hab : a < b) :
    HasCauchyLeftImproper (fun x => InverseSquareRoot (x - a)) a b (2 * Real.sqrt (b - a)) := by
  refine ⟨continuousOn_const.div (continuousOn_id.sub continuousOn_const).sqrt
    (fun x hx => (Real.sqrt_pos.2 (sub_pos.mpr hx.1)).ne'), hab, ?_⟩
  have h : Tendsto (fun t => 2 * Real.sqrt (b - a) - 2 * Real.sqrt (t - a)) (𝓝[>] a)
      (𝓝 (2 * Real.sqrt (b - a))) := by
    have hc : Continuous (fun t => 2 * Real.sqrt (b - a) - 2 * Real.sqrt (t - a)) :=
      continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const).sqrt)
    simpa using (hc.tendsto a).mono_left (nhdsWithin_le_nhds : 𝓝[>] a ≤ 𝓝 a)
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT hab] with t ht
  rw [intervalIntegral.integral_comp_sub_right InverseSquareRoot,
    positiveRootIntegral (sub_pos.mpr ht.1) (sub_le_sub_right ht.2.le a)]

private theorem weightedRoot (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    CauchyLeftAbsolutelyConverges (fun x => f x / Real.sqrt (x - a)) a b := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hM' : 0 ≤ M := (norm_nonneg _).trans (hM b (right_mem_Icc.mpr hab.le))
  have h := shiftedRoot hab
  have hg : HasCauchyLeftImproper (fun x => M * InverseSquareRoot (x - a)) a b
      (M * (2 * Real.sqrt (b - a))) := by
    simpa only [zero_mul, add_zero] using exercise_8_4_8_linear h h M 0
  apply exercise_8_4_4 ((hf.mono Ioc_subset_Icc_self).div
    (continuousOn_id.sub continuousOn_const).sqrt
    (fun x hx => (Real.sqrt_pos.2 (sub_pos.mpr hx.1)).ne')) (p527_l29 hg
      (fun x _ => mul_nonneg hM' (one_div_nonneg.mpr (Real.sqrt_nonneg _))))
  intro x hx
  have hm := hM x (Ioc_subset_Icc_self hx)
  rw [Real.norm_eq_abs] at hm
  simp only [Pi.div_apply, Pi.sub_apply, id_eq]
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), InverseSquareRoot, p525_l16, ← mul_div_assoc,
    mul_one]
  exact (div_le_div_of_nonneg_right hm (Real.sqrt_nonneg _)).trans (le_abs_self _)

private theorem leftSimpleRoot (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hne : ∀ x ∈ Icc a b, q x ≠ 0)
    (he : ∀ x ∈ Icc a b, p x = (x - a) * q x) :
    ∃ L, HasCauchyLeftImproper (fun x => f x / Real.sqrt |p x|) a b L := by
  have hc := hf.div hq.abs.sqrt fun x hx => (Real.sqrt_pos.2 (abs_pos.mpr (hne x hx))).ne'
  obtain ⟨L, hL⟩ := (weightedRoot hab hc).1
  refine ⟨L, leftLimitCongr hL ?_⟩
  intro x hx
  dsimp only
  rw [he x (Ioc_subset_Icc_self hx), abs_mul, abs_of_pos (sub_pos.mpr hx.1),
    Real.sqrt_mul (sub_nonneg.mpr hx.1.le), div_mul_eq_div_div_swap, Pi.div_apply]

private theorem rightSimpleRoot (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hne : ∀ x ∈ Icc a b, q x ≠ 0)
    (he : ∀ x ∈ Icc a b, p x = (b - x) * q x) :
    ∃ R, HasCauchyRightImproper (fun x => f x / Real.sqrt |p x|) a b R := by
  have hm : MapsTo (fun x => -x) (Icc (-b) (-a)) (Icc a b) := by
    intro x hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨L, hL⟩ := leftSimpleRoot (p := fun x => p (-x)) (neg_lt_neg hab)
    (hf.comp continuous_neg.continuousOn hm) (hq.comp continuous_neg.continuousOn hm)
    (fun x hx => hne _ (hm hx)) (by
      intro x hx
      rw [he _ (hm hx)]
      simp only [Function.comp_def]
      ring)
  exact ⟨L, reflectLeftLimit (f := fun x => f x / Real.sqrt |p x|) hL⟩

def exercise_8_4_3_weight (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x / Real.sqrt |x * (x - 1) * (x - 2) * (x - 3)|

abbrev FourRootIntegrand := exercise_8_4_3_weight

def exercise_8_4_3_definition (f : ℝ → ℝ) (I : ℝ) : Prop :=
  ∃ A B C, HasCauchyBothEndpoints (FourRootIntegrand f) 0 (1 / 2) 1 A ∧
    HasCauchyBothEndpoints (FourRootIntegrand f) 1 (3 / 2) 2 B ∧
    HasCauchyBothEndpoints (FourRootIntegrand f) 2 (5 / 2) 3 C ∧ I = A + B + C

abbrev FourRootIntegralBySixIndependentLimits := exercise_8_4_3_definition

theorem exercise_8_4_3 (hf : ContinuousOn f (Icc 0 3)) :
    ∃ I, FourRootIntegralBySixIndependentLimits f I := by
  let p := fun x : ℝ => x * (x - 1) * (x - 2) * (x - 3)
  have hsub (s t : ℝ) (hs : 0 ≤ s) (ht : t ≤ 3) : ContinuousOn f (Icc s t) :=
    hf.mono (Icc_subset_Icc hs ht)
  obtain ⟨A, hA⟩ := leftSimpleRoot (p := p) (q := fun x => (x - 1) * (x - 2) * (x - 3))
    (by norm_num : (0 : ℝ) < 1 / 2) (hsub _ _ le_rfl (by norm_num)) (by fun_prop)
    (by
      intro x hx
      apply mul_ne_zero <;> first | (apply mul_ne_zero <;> linarith [hx.1, hx.2]) | linarith [hx.1, hx.2]) (by intro x _; dsimp [p]; ring)
  obtain ⟨B, hB⟩ := rightSimpleRoot (p := p) (q := fun x => -x * (x - 2) * (x - 3))
    (by norm_num : (1 : ℝ) / 2 < 1) (hsub _ _ (by norm_num) (by norm_num)) (by fun_prop)
    (by
      intro x hx
      apply mul_ne_zero <;> first | (apply mul_ne_zero <;> linarith [hx.1, hx.2]) | linarith [hx.1, hx.2]) (by intro x _; dsimp [p]; ring)
  obtain ⟨C, hC⟩ := leftSimpleRoot (p := p) (q := fun x => x * (x - 2) * (x - 3))
    (by norm_num : (1 : ℝ) < 3 / 2) (hsub _ _ (by norm_num) (by norm_num)) (by fun_prop)
    (by
      intro x hx
      apply mul_ne_zero <;> first | (apply mul_ne_zero <;> linarith [hx.1, hx.2]) | linarith [hx.1, hx.2]) (by intro x _; dsimp [p]; ring)
  obtain ⟨D, hD⟩ := rightSimpleRoot (p := p) (q := fun x => -x * (x - 1) * (x - 3))
    (by norm_num : (3 : ℝ) / 2 < 2) (hsub _ _ (by norm_num) (by norm_num)) (by fun_prop)
    (by
      intro x hx
      apply mul_ne_zero <;> first | (apply mul_ne_zero <;> linarith [hx.1, hx.2]) | linarith [hx.1, hx.2]) (by intro x _; dsimp [p]; ring)
  obtain ⟨E, hE⟩ := leftSimpleRoot (p := p) (q := fun x => x * (x - 1) * (x - 3))
    (by norm_num : (2 : ℝ) < 5 / 2) (hsub _ _ (by norm_num) (by norm_num)) (by fun_prop)
    (by
      intro x hx
      apply mul_ne_zero <;> first | (apply mul_ne_zero <;> linarith [hx.1, hx.2]) | linarith [hx.1, hx.2]) (by intro x _; dsimp [p]; ring)
  obtain ⟨F, hF⟩ := rightSimpleRoot (p := p) (q := fun x => -x * (x - 1) * (x - 2))
    (by norm_num : (5 : ℝ) / 2 < 3) (hsub _ _ (by norm_num) le_rfl) (by fun_prop)
    (by
      intro x hx
      apply mul_ne_zero <;> first | (apply mul_ne_zero <;> linarith [hx.1, hx.2]) | linarith [hx.1, hx.2]) (by intro x _; dsimp [p]; ring)
  exact ⟨(A + B) + (C + D) + (E + F), A + B, C + D, E + F,
    ⟨A, B, hA, hB, rfl⟩, ⟨C, D, hC, hD, rfl⟩, ⟨E, F, hE, hF, rfl⟩, rfl⟩

abbrev ContinuousNumeratorGivesSixConvergentRootIntegrals := @exercise_8_4_3

theorem exercise_8_4_5 (hf : ContinuousOn f (Icc (-1) 1)) :
    ∃ I, HasCauchyBothEndpoints (fun x => f x / Real.sqrt (1 - x ^ 2)) (-1) 0 1 I := by
  obtain ⟨L, hL⟩ := leftSimpleRoot (p := fun x => 1 - x ^ 2) (q := fun x => 1 - x)
    (by norm_num : (-1 : ℝ) < 0) (hf.mono (Icc_subset_Icc le_rfl zero_le_one))
    (by fun_prop) (by intro x hx; linarith [hx.2]) (by intro x _; ring)
  obtain ⟨R, hR⟩ := rightSimpleRoot (p := fun x => 1 - x ^ 2) (q := fun x => 1 + x)
    zero_lt_one (hf.mono (Icc_subset_Icc (by norm_num) le_rfl))
    (by fun_prop) (by intro x hx; linarith [hx.1]) (by intro x _; ring)
  refine ⟨L + R, L, R, leftLimitCongr hL ?_, rightLimitCongr hR ?_, rfl⟩
  · intro x hx
    dsimp only
    rw [abs_of_nonneg (show 0 ≤ 1 - x ^ 2 by nlinarith [hx.1, hx.2])]
  · intro x hx
    dsimp only
    rw [abs_of_nonneg (show 0 ≤ 1 - x ^ 2 by nlinarith [hx.1, hx.2])]

abbrev AllContinuousNumeratorsForTheArcsineWeight := @exercise_8_4_5

abbrev note_229 := @exercise_8_4_5
abbrev ArcsineWeightRequiresNoEndpointZeros := @note_229

end

end Bruckner.ElementaryRealAnalysis.Chapter08
