import Bruckner.ElementaryRealAnalysis.Chapter05.ContinuityRelativeExercises
import Bruckner.ElementaryRealAnalysis.Chapter07.Derivative
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! §7.6.2, Exercises 8–11. Chords have distinct endpoints; a mean-value
point must have a genuine derivative, not just a value of `deriv`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter
open scoped Topology

variable {a b x y : ℝ} {f : ℝ → ℝ}

namespace MeanApplications

theorem chord (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hne : x ≠ y) :
    ∃ c ∈ Ioo a b, deriv f c = slope f x y := by
  have ordered {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u < v) :
      ∃ c ∈ Ioo a b, deriv f c = slope f u v := by
    have hsub := Ioo_subset_Ioo hu.1 hv.2
    obtain ⟨c, h, he⟩ := exists_deriv_eq_slope' f huv
      (hc.mono (Icc_subset_Icc hu.1 hv.2)) (hd.mono hsub)
    exact ⟨c, hsub h, he⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact ordered hx hy h
  · rw [slope_comm]
    exact ordered hy hx h

end MeanApplications

abbrev exercise_7_6_8_definition := Chapter05.exercise_5_4_20_definition

abbrev LipschitzConditionForMeanValueTheorem := exercise_7_6_8_definition

theorem note_187 (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (M : ℝ) :
    (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ M * |x - y|) ↔
      ∀ x ∈ Ioo a b, |deriv f x| ≤ M := by
  constructor
  · intro h x hx
    have hx' := (hd x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
    apply le_of_tendsto ((p419_l15 _ _ _).mp hx'.hasDerivAt).abs
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)] with y hne hy
    rw [abs_div]
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (show y ≠ x from hne)))).mpr
      (h y hy x (Ioo_subset_Icc_self hx))
  · intro h x hx y hy
    by_cases hxy : x = y
    · simp [hxy]
    obtain ⟨c, hcin, he⟩ := MeanApplications.chord hc hd hy hx (Ne.symm hxy)
    have hb := h c hcin
    rw [he, slope_def_field, abs_div] at hb
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).mp hb

abbrev SameLipschitzAndDerivativeBound := @note_187

theorem exercise_7_6_8 (hc : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) :
    (∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ M * |x - y|) ↔
      ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Ioo a b, |deriv f x| ≤ M :=
  exists_congr fun M => and_congr_right fun _ => note_187 hc hd M

abbrev LipschitzIffBoundedInteriorDerivative := @exercise_7_6_8

def exercise_7_6_9_definition (f : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  {m | ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, x ≠ y ∧ slope f x y = m}

abbrev ChordSlopes := exercise_7_6_9_definition

theorem exercise_7_6_9_a (hc : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) :
    ChordSlopes f a b ⊆ deriv f '' Ioo a b := by
  rintro _ ⟨x, hx, y, hy, hne, rfl⟩
  exact MeanApplications.chord hc hd hx hy hne

abbrev ChordSlopesAreInteriorDerivatives := @exercise_7_6_9_a

theorem note_188 (hm : StrictMonoOn f (Icc a b)) : ChordSlopes f a b ⊆ Ioi 0 := by
  rintro _ ⟨x, hx, y, hy, hne, rfl⟩
  exact hm.slope_pos hx hy hne

abbrev IncreasingFunctionsHavePositiveChordSlopes := @note_188

theorem exercise_7_6_9_b :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc (-1) 1) ∧ DifferentiableOn ℝ f (Ioo (-1) 1) ∧
      0 ∈ deriv f '' Ioo (-1) 1 ∧ 0 ∉ ChordSlopes f (-1) 1 := by
  have hd : Differentiable ℝ (fun x : ℝ => x ^ 3) :=
    fun x => (hasDerivAt_pow 3 x).differentiableAt
  refine ⟨_, hd.continuous.continuousOn, hd.differentiableOn,
    ⟨0, by norm_num, ?_⟩, ?_⟩
  · norm_num [(hasDerivAt_pow 3 (0 : ℝ)).deriv]
  · have hm : StrictMono (fun x : ℝ => x ^ 3) := (show Odd 3 from ⟨1, rfl⟩).strictMono_pow
    exact fun h => (lt_irrefl (0 : ℝ)) (note_188 (hm.strictMonoOn (Icc (-1) 1)) h)

abbrev FlatCubicTangentIsNotAChordSlope := exercise_7_6_9_b

theorem exercise_7_6_10 (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ t ∈ Ioo a b, HasDerivAt f ((f b - f a) / (b - a)) t := by
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f hab hc hd
  exact ⟨t, ht, ((hd t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt.congr_deriv he⟩

abbrev InstantaneousRateEqualsAverageRate := @exercise_7_6_10

theorem exercise_7_6_10_car {s : ℝ → ℝ} (hc : ContinuousOn s (Icc 0 2))
    (hd : DifferentiableOn ℝ s (Ioo 0 2)) (hmiles : s 2 - s 0 = 100) :
    ∃ t ∈ Ioo (0 : ℝ) 2, HasDerivAt s 50 t := by
  simpa only [hmiles, sub_zero, show (100 : ℝ) / 2 = 50 by norm_num] using
    exercise_7_6_10 (by norm_num : (0 : ℝ) < 2) hc hd

abbrev HundredMilesForwardInTwoHours := @exercise_7_6_10_car

theorem exercise_7_6_10_unsigned :
    ∃ s : ℝ → ℝ, ContinuousOn s (Icc 0 2) ∧ DifferentiableOn ℝ s (Ioo 0 2) ∧
      StrictAnti s ∧ |s 2 - s 0| = 100 ∧ ¬ ∃ t ∈ Ioo (0 : ℝ) 2, HasDerivAt s 50 t := by
  let s : ℝ → ℝ := fun t => -50 * t
  have hs (t : ℝ) : HasDerivAt s (-50) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-50 : ℝ)
  have hd : Differentiable ℝ s := fun t => (hs t).differentiableAt
  refine ⟨s, hd.continuous.continuousOn, hd.differentiableOn, ?_, by norm_num [s], ?_⟩
  · exact fun _ _ h => mul_lt_mul_of_neg_left h (by norm_num : (-50 : ℝ) < 0)
  · rintro ⟨t, _, ht⟩
    exact (by norm_num : (-50 : ℝ) ≠ 50) ((hs t).unique ht)

abbrev UnsignedDistanceDoesNotFixVelocityDirection := exercise_7_6_10_unsigned

theorem exercise_7_6_11_corner :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc (-1) 1) ∧ ¬ DifferentiableAt ℝ f 0 ∧
      (∀ x ≠ 0, DifferentiableAt ℝ f x) ∧
      ¬ ∃ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f ((f 1 - f (-1)) / (1 - (-1))) t := by
  refine ⟨abs, continuous_abs.continuousOn, not_differentiableAt_abs_zero,
    fun _ hx => differentiableAt_abs hx, ?_⟩
  rintro ⟨t, _, ht⟩
  rcases lt_trichotomy t 0 with hn | rfl | hp
  · have h := (hasDerivAt_abs_neg hn).unique ht
    norm_num at h
  · exact not_differentiableAt_abs_zero ht.differentiableAt
  · have h := (hasDerivAt_abs_pos hp).unique ht
    norm_num at h

abbrev CornerCanPreventMeanValuePoint := exercise_7_6_11_corner

theorem exercise_7_6_11_jump :
    ∃ f : ℝ → ℝ, DifferentiableOn ℝ f (Ioo 0 1) ∧ ¬ ContinuousWithinAt f (Icc 0 1) 0 ∧
      ContinuousWithinAt f (Icc 0 1) 1 ∧
      ¬ ∃ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f ((f 1 - f 0) / (1 - 0)) t := by
  let f : ℝ → ℝ := fun t => if t = 0 then 1 else 0
  have hd {t : ℝ} (ht : 0 < t) : HasDerivAt f 0 t := by
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact if_neg (ne_of_gt hy)
  refine ⟨f, fun _ ht => (hd ht.1).differentiableAt.differentiableWithinAt, ?_,
    (hd zero_lt_one).continuousAt.continuousWithinAt, ?_⟩
  · intro hc
    have h := (hc.mono Ioc_subset_Icc_self).tendsto
    rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one] at h
    have hl : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp [f, (show 0 < y from hy).ne']
    have he := tendsto_nhds_unique h hl
    norm_num [f] at he
  · rintro ⟨t, ht, hv⟩
    have h := (hd ht.1).unique hv
    norm_num [f] at h

abbrev EndpointJumpCanPreventMeanValuePoint := exercise_7_6_11_jump

end Bruckner.ElementaryRealAnalysis.Chapter07
