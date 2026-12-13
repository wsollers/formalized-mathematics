import Bruckner.ElementaryRealAnalysis.Chapter07.LocalExtremaOscillation
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! §7.10, Exercise 14. A and B use strict inequalities. In C, "below"
and "above" permit contact, as on p. 448 and in Note 211. The ambient
open interval and the smaller witnessing interval are kept explicit. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter
open scoped Topology
noncomputable section

def exercise_7_10_14_def_a (f : ℝ → ℝ) (a b x : ℝ) : Prop :=
  ∃ l ∈ Ico a x, ∃ r ∈ Ioc x b,
    (StrictMonoOn (deriv f) (Ioo l x) ∧ StrictAntiOn (deriv f) (Ioo x r)) ∨
    (StrictAntiOn (deriv f) (Ioo l x) ∧ StrictMonoOn (deriv f) (Ioo x r))

abbrev InflectionA := exercise_7_10_14_def_a

def exercise_7_10_14_def_b (f : ℝ → ℝ) (a b x : ℝ) : Prop :=
  ∃ l ∈ Ico a x, ∃ r ∈ Ioc x b,
    (∀ t ∈ Ioo l r, t ≠ x → deriv f t < deriv f x) ∨
    (∀ t ∈ Ioo l r, t ≠ x → deriv f x < deriv f t)

abbrev InflectionB := exercise_7_10_14_def_b

def exercise_7_10_14_def_c (f : ℝ → ℝ) (a b x : ℝ) : Prop :=
  let T := fun t => f x + deriv f x * (t - x)
  ∃ l ∈ Ico a x, ∃ r ∈ Ioc x b,
    ((∀ t ∈ Ioo l x, T t ≤ f t) ∧ (∀ t ∈ Ioo x r, f t ≤ T t)) ∨
    ((∀ t ∈ Ioo l x, f t ≤ T t) ∧ (∀ t ∈ Ioo x r, T t ≤ f t))

abbrev InflectionC := exercise_7_10_14_def_c

variable {f : ℝ → ℝ} {a b x : ℝ}

private theorem changeIntervals {l r : ℝ} (hl : l ∈ Ico a x) (hr : r ∈ Ioc x b) :
    Ioc l x ⊆ Ioo a b ∧ Ico x r ⊆ Ioo a b :=
  ⟨fun _ ht => ⟨hl.1.trans_lt ht.1, ht.2.trans_lt (hr.1.trans_le hr.2)⟩,
    fun _ ht => ⟨(hl.1.trans_lt hl.2).trans_le ht.1, ht.2.trans_le hr.2⟩⟩

theorem exercise_7_10_14_e (hd : DifferentiableOn ℝ f (Ioo a b)) :
    InflectionA f a b x ↔
      ∃ l ∈ Ico a x, ∃ r ∈ Ioc x b,
        (StrictConvexOn ℝ (Ioc l x) f ∧ StrictConcaveOn ℝ (Ico x r) f) ∨
        (StrictConcaveOn ℝ (Ioc l x) f ∧ StrictConvexOn ℝ (Ico x r) f) := by
  have diff (t) (ht : t ∈ Ioo a b) := hd.differentiableAt (isOpen_Ioo.mem_nhds ht)
  constructor
  · rintro ⟨l, hl, r, hr, h⟩
    obtain ⟨hL, hR⟩ := changeIntervals hl hr
    refine ⟨l, hl, r, hr, ?_⟩
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨StrictMonoOn.strictConvexOn_of_deriv (convex_Ioc _ _)
        (hd.continuousOn.mono hL) (by rwa [interior_Ioc]),
        StrictAntiOn.strictConcaveOn_of_deriv (convex_Ico _ _)
          (hd.continuousOn.mono hR) (by rwa [interior_Ico])⟩
    · exact .inr ⟨StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioc _ _)
        (hd.continuousOn.mono hL) (by rwa [interior_Ioc]),
        StrictMonoOn.strictConvexOn_of_deriv (convex_Ico _ _)
          (hd.continuousOn.mono hR) (by rwa [interior_Ico])⟩
  · rintro ⟨l, hl, r, hr, h⟩
    obtain ⟨hL, hR⟩ := changeIntervals hl hr
    refine ⟨l, hl, r, hr, ?_⟩
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨(h₁.strictMonoOn_deriv fun t ht => diff t (hL ht)).mono Ioo_subset_Ioc_self,
        (h₂.strictAntiOn_deriv fun t ht => diff t (hR ht)).mono Ioo_subset_Ico_self⟩
    · exact .inr ⟨(h₁.strictAntiOn_deriv fun t ht => diff t (hL ht)).mono Ioo_subset_Ioc_self,
        (h₂.strictMonoOn_deriv fun t ht => diff t (hR ht)).mono Ioo_subset_Ico_self⟩

abbrev InflectionAExactlyStrictChangeOfCurvature := @exercise_7_10_14_e

theorem exercise_7_10_14_a (hd : DifferentiableOn ℝ f (Ioo a b))
    (h : InflectionA f a b x) : InflectionB f a b x := by
  obtain ⟨l, hl, r, hr, h⟩ := (exercise_7_10_14_e hd).mp h
  obtain ⟨hL, hR⟩ := changeIntervals hl hr
  have diff (t) (ht : t ∈ Ioo a b) := hd.differentiableAt (isOpen_Ioo.mem_nhds ht)
  have dL (t) (ht : t ∈ Ioc l x) := diff t (hL ht)
  have dR (t) (ht : t ∈ Ico x r) := diff t (hR ht)
  refine ⟨l, hl, r, hr, ?_⟩
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · left
    intro t ht hne
    rcases hne.lt_or_gt with htx | hxt
    · exact h₁.strictMonoOn_deriv dL ⟨ht.1, htx.le⟩ ⟨hl.2, le_rfl⟩ htx
    · exact h₂.strictAntiOn_deriv dR ⟨le_rfl, hr.1⟩ ⟨hxt.le, ht.2⟩ hxt
  · right
    intro t ht hne
    rcases hne.lt_or_gt with htx | hxt
    · exact h₁.strictAntiOn_deriv dL ⟨ht.1, htx.le⟩ ⟨hl.2, le_rfl⟩ htx
    · exact h₂.strictMonoOn_deriv dR ⟨le_rfl, hr.1⟩ ⟨hxt.le, ht.2⟩ hxt

abbrev InflectionAImpliesDerivativeExtremum := @exercise_7_10_14_a

theorem exercise_7_10_14_b (hd : DifferentiableOn ℝ f (Ioo a b))
    (h : InflectionB f a b x) : InflectionC f a b x := by
  obtain ⟨l, hl, r, hr, h⟩ := h
  have mean (u v : ℝ) (hu : l < u) (huv : u < v) (hv : v < r) :
      ∃ z ∈ Ioo u v, f v - f u = deriv f z * (v - u) := by
    have hs : Icc u v ⊆ Ioo a b := fun _ ht =>
      ⟨(hl.1.trans_lt hu).trans_le ht.1, ht.2.trans_lt (hv.trans_le hr.2)⟩
    obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope f huv (hd.continuousOn.mono hs)
      (hd.mono (Ioo_subset_Icc_self.trans hs))
    exact ⟨z, hz, ((eq_div_iff (sub_ne_zero.mpr huv.ne')).mp he).symm⟩
  refine ⟨l, hl, r, hr, ?_⟩
  rcases h with h | h
  · left
    constructor
    · intro t ht
      obtain ⟨z, hz, he⟩ := mean t x ht.1 ht.2 hr.1
      have hz' := h z ⟨ht.1.trans hz.1, hz.2.trans hr.1⟩ hz.2.ne
      linarith [mul_lt_mul_of_pos_right hz' (sub_pos.mpr ht.2)]
    · intro t ht
      obtain ⟨z, hz, he⟩ := mean x t hl.2 ht.1 ht.2
      have hz' := h z ⟨hl.2.trans hz.1, hz.2.trans ht.2⟩ hz.1.ne'
      linarith [mul_lt_mul_of_pos_right hz' (sub_pos.mpr ht.1)]
  · right
    constructor
    · intro t ht
      obtain ⟨z, hz, he⟩ := mean t x ht.1 ht.2 hr.1
      have hz' := h z ⟨ht.1.trans hz.1, hz.2.trans hr.1⟩ hz.2.ne
      linarith [mul_lt_mul_of_pos_right hz' (sub_pos.mpr ht.2)]
    · intro t ht
      obtain ⟨z, hz, he⟩ := mean x t hl.2 ht.1 ht.2
      have hz' := h z ⟨hl.2.trans hz.1, hz.2.trans ht.2⟩ hz.1.ne'
      linarith [mul_lt_mul_of_pos_right hz' (sub_pos.mpr ht.1)]

abbrev DerivativeExtremumImpliesTangentCrossing := @exercise_7_10_14_b

theorem exercise_7_10_14_c :
    ∃ F : ℝ → ℝ, Differentiable ℝ F ∧ InflectionB F (-1) 1 0 ∧ ¬ InflectionA F (-1) 1 0 := by
  let F := fun t : ℝ => ∫ s in (0 : ℝ)..t, OscillatingQuartic s
  have hD (t : ℝ) : HasDerivAt F (OscillatingQuartic t) t :=
    (exercise_7_5_2_a.1.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have he : deriv F = OscillatingQuartic := funext fun t => (hD t).deriv
  refine ⟨F, fun t => (hD t).differentiableAt, ?_, ?_⟩
  · refine ⟨-1, ⟨le_rfl, by norm_num⟩, 1, ⟨by norm_num, le_rfl⟩, .inr ?_⟩
    intro t _ ht
    rw [he, exercise_7_5_2_b.1]
    exact mul_pos (show 0 < t ^ 4 by positivity)
      (show 0 < 2 + Real.sin t⁻¹ by linarith [Real.neg_one_le_sin t⁻¹])
  · rintro ⟨l, hl, r, hr, h⟩
    rw [he] at h
    obtain ⟨⟨u, hu, hu', hpu⟩, ⟨v, hv, hv', hpv⟩⟩ :=
      exercise_7_5_2_c (Ioo l r) (Ioo_mem_nhds hl.2 hr.1)
    rcases h with ⟨_, ha⟩ | ⟨_, hm⟩
    · have hn : derivWithin OscillatingQuartic (Ioo 0 r) u ≤ 0 := ha.antitoneOn.derivWithin_nonpos
      rw [derivWithin_of_mem_nhds (Ioo_mem_nhds hu' hu.2)] at hn
      exact hpu.not_ge hn
    · have hn : 0 ≤ derivWithin OscillatingQuartic (Ioo 0 r) v := hm.monotoneOn.derivWithin_nonneg
      rw [derivWithin_of_mem_nhds (Ioo_mem_nhds hv' hv.2)] at hn
      exact hpv.not_ge hn

abbrev StrictDerivativeMinimumWithoutCurvatureSwitch := exercise_7_10_14_c

end

end Bruckner.ElementaryRealAnalysis.Chapter07
