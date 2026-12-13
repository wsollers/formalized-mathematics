import Bruckner.ElementaryRealAnalysis.Chapter07.DiniApplications
import Bruckner.ElementaryRealAnalysis.Chapter13.TypicalCurvesConsequences
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Examples 13.114–115. The examples concern graphs on the real line.
In the second example the absolute value can have corners even away from
zero, so we compare secants rather than assuming differentiability there. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter Real
open scoped Topology

theorem example_13_114_axis :
    (∀ x ∈ Ioo (-π) 0, sin x < 0) ∧ (∀ x ∈ Ioo 0 π, 0 < sin x) ∧
      CrossesAt13 univ sin 0 0 0 := by
  refine ⟨fun _ hx => sin_neg_of_neg_of_neg_pi_lt hx.2 hx.1,
    fun _ hx => sin_pos_of_pos_of_lt_pi hx.1 hx.2, mem_univ _, by simp, π, pi_pos, .inl ?_⟩
  simp only [zero_sub, zero_add, zero_mul]
  exact ⟨fun t _ ht => sin_nonpos_of_nonpos_of_neg_pi_le ht.2 ht.1,
    fun t _ ht => sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2⟩

abbrev SineChangesSignAcrossTheOrigin := example_13_114_axis

theorem example_13_114_origin (m : ℝ) : CrossesAt13 univ sin 0 m 0 := by
  rcases eq_or_ne m 1 with rfl | hm
  · refine ⟨mem_univ _, by simp, 1, zero_lt_one, .inr ⟨?_, ?_⟩⟩
    · intro t _ ht
      have h := abs_le.mp (abs_sin_le_abs (x := t))
      rw [abs_of_nonpos ht.2] at h
      linarith [h.1]
    · intro t _ ht
      have h := abs_le.mp (abs_sin_le_abs (x := t))
      rw [abs_of_nonneg ht.1] at h
      linarith [h.2]
  · exact p937_l26 (hasDerivAt_sin 0) (by simpa using hm) (by simp)

abbrev EveryLineThroughTheOriginCrossesSine := example_13_114_origin

theorem example_13_114_horizontal : (∀ t, sin t ≤ 1) ∧ ∀ x, ¬ CrossesAt13 univ sin x 0 1 := by
  refine ⟨sin_le_one, ?_⟩
  rintro x ⟨_, he, δ, hδ, h⟩
  simp only [zero_mul, zero_add] at he h
  obtain ⟨k, hk⟩ := sin_eq_one_iff.mp he
  let r := min δ π
  have hr : 0 < r := lt_min hδ pi_pos
  have hd : r ≤ δ := min_le_left _ _
  have hc : cos r < 1 := by
    rw [← cos_zero]
    exact strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hr.le, min_le_right _ _⟩ hr
  rcases h with ⟨_, h⟩ | ⟨h, _⟩
  · have ht := h (x + r) trivial ⟨by linarith, by linarith⟩
    rw [show x + r = r + π / 2 + k * (2 * π) by linarith,
      sin_add_int_mul_two_pi, sin_add_pi_div_two] at ht
    exact hc.not_ge ht
  · have ht := h (x - r) trivial ⟨by linarith, by linarith⟩
    rw [show x - r = π / 2 - r + k * (2 * π) by linarith,
      sin_add_int_mul_two_pi, sin_pi_div_two_sub] at ht
    exact hc.not_ge ht

abbrev SineNeverCrossesTheHorizontalLineAtOne := example_13_114_horizontal

theorem example_13_114 (m : ℝ) :
    CrossesAt13 univ sin (π / 2) m (1 - m * (π / 2)) ↔ m ≠ 0 := by
  constructor
  · rintro h rfl
    exact example_13_114_horizontal.2 (π / 2) (by simpa using h)
  · intro hm
    exact p937_l26 (hasDerivAt_sin _) (by rwa [cos_pi_div_two])
      (by rw [sin_pi_div_two]; ring)

abbrev PreciselyNonhorizontalLinesCrossAtTheSineMaximum := example_13_114

def example_13_115_function (t : ℝ) := √|t| * sin (1 / t)
abbrev RootSineCurve := example_13_115_function

def example_13_115_modulus (t : ℝ) := |RootSineCurve t|
abbrev AbsoluteRootSineCurve := example_13_115_modulus

theorem figure_13_9 (t : ℝ) :
    RootSineCurve t ∈ Icc (-√|t|) (√|t|) ∧ AbsoluteRootSineCurve t ∈ Icc 0 (√|t|) ∧
    RootSineCurve (-t) = -RootSineCurve t ∧ AbsoluteRootSineCurve (-t) = AbsoluteRootSineCurve t := by
  have hb : |RootSineCurve t| ≤ √|t| := by
    rw [RootSineCurve, example_13_115_function, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_sin_le_one _)
  have hodd : RootSineCurve (-t) = -RootSineCurve t := by
    simp only [RootSineCurve, example_13_115_function, abs_neg, div_neg, sin_neg, mul_neg]
  exact ⟨abs_le.mp hb, ⟨abs_nonneg _, hb⟩, hodd, congrArg abs hodd |>.trans (abs_neg _)⟩

abbrev RootSineEnvelopesAndReflection := figure_13_9

theorem example_13_115_continuous :
    RootSineCurve 0 = 0 ∧ AbsoluteRootSineCurve 0 = 0 ∧
    Continuous RootSineCurve ∧ Continuous AbsoluteRootSineCurve := by
  have h := Chapter07.exercise_7_13_11_a
  exact ⟨h.1, (congrArg abs h.1).trans abs_zero, h.2.1, h.2.1.abs⟩

abbrev BothRootSineGraphsAreContinuousThroughTheOrigin := example_13_115_continuous

private theorem rootSineHits13 (m : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∃ t ∈ Ioo 0 δ, m * t < RootSineCurve t) ∧ (∃ t ∈ Ioo 0 δ, RootSineCurve t < m * t) := by
  have h := Chapter07.exercise_7_13_11_a.2.2.2.2.1
  have h₁ : (m : EReal) < Chapter07.UpperRightDini RootSineCurve 0 :=
    (EReal.coe_lt_top m).trans_eq h.2.1.symm
  have h₂ : Chapter07.LowerRightDini RootSineCurve 0 < (m : EReal) :=
    h.2.2.2.trans_lt (EReal.bot_lt_coe m)
  have hz := example_13_115_continuous.1
  constructor
  · obtain ⟨t, ht, hs⟩ := (nhdsGT_basis (0 : ℝ)).frequently_iff.mp
      ((frequently_lt_of_lt_limsup) h₁) δ hδ
    refine ⟨t, ht, ?_⟩
    change (m : EReal) < (slope RootSineCurve 0 t : EReal) at hs
    rwa [EReal.coe_lt_coe_iff, slope_def_field, hz, sub_zero, sub_zero, lt_div_iff₀ ht.1] at hs
  · obtain ⟨t, ht, hs⟩ := (nhdsGT_basis (0 : ℝ)).frequently_iff.mp
      ((frequently_lt_of_liminf_lt) h₂) δ hδ
    refine ⟨t, ht, ?_⟩
    change (slope RootSineCurve 0 t : EReal) < (m : EReal) at hs
    rwa [EReal.coe_lt_coe_iff, slope_def_field, hz, sub_zero, sub_zero, div_lt_iff₀ ht.1] at hs

theorem example_13_115 (m c : ℝ) :
    ¬ CrossesAt13 univ RootSineCurve 0 m c ∧ ¬ CrossesAt13 univ AbsoluteRootSineCurve 0 m c := by
  constructor
  · rintro ⟨_, he, δ, hδ, h⟩
    have hc : c = 0 := by simpa [example_13_115_continuous.1] using he.symm
    obtain ⟨⟨y, hy, h₁⟩, z, hz, h₂⟩ := rootSineHits13 m hδ
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · linarith [h z trivial ⟨hz.1.le, by linarith [hz.2]⟩]
    · linarith [h y trivial ⟨hy.1.le, by linarith [hy.2]⟩]
  · rintro ⟨_, he, δ, hδ, h⟩
    have hc : c = 0 := by simpa [example_13_115_continuous.2.1] using he.symm
    rcases h with ⟨h, _⟩ | ⟨_, h⟩
    · obtain ⟨y, hy, h₁⟩ := (rootSineHits13 (-m) hδ).1
      have hh := h (-y) trivial ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [(figure_13_9 y).2.2.2] at hh
      have hle : RootSineCurve y ≤ AbsoluteRootSineCurve y := le_abs_self _
      linarith
    · obtain ⟨y, hy, h₁⟩ := (rootSineHits13 m hδ).1
      have hle : RootSineCurve y ≤ AbsoluteRootSineCurve y := le_abs_self _
      linarith [h y trivial ⟨hy.1.le, by linarith [hy.2]⟩]

abbrev NeitherRootSineGraphCanBeCrossedAtTheOrigin := example_13_115

private theorem steep_cross13 {f : ℝ → ℝ} {x m M : ℝ}
    (h : ∀ᶠ y in 𝓝[≠] x, |slope f x y| < M) (hm : M < |m|) :
    CrossesAt13 univ f x m (f x - m * x) := by
  apply crossing_of_eventual_slopes13 (mem_univ _)
  rw [← compl_eq_univ_sdiff]
  rcases le_total 0 m with hpos | hneg
  · rw [abs_of_nonneg hpos] at hm
    exact .inr (h.mono fun _ hy => ((abs_lt.mp hy).2.trans hm).le)
  · rw [abs_of_nonpos hneg] at hm
    exact .inl (h.mono fun _ hy => by linarith [(abs_lt.mp hy).1])

theorem example_13_115_away {x : ℝ} (hx : x ≠ 0) :
    ∃ M > 0, ∀ m : ℝ, M < |m| →
      CrossesAt13 univ RootSineCurve x m (RootSineCurve x - m * x) ∧
      CrossesAt13 univ AbsoluteRootSineCurve x m (AbsoluteRootSineCurve x - m * x) := by
  have hd : DifferentiableAt ℝ RootSineCurve x := by
    change DifferentiableAt ℝ (fun t : ℝ => √|t| * sin (1 / t)) x
    simp only [one_div]
    exact ((differentiableAt_abs hx).sqrt (abs_pos.mpr hx).ne').mul
      (hasDerivAt_inv hx).sin.differentiableAt
  let M := |deriv RootSineCurve x| + 1
  have hs : ∀ᶠ y in 𝓝[≠] x, |slope RootSineCurve x y| < M :=
    (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).abs.eventually_lt_const (lt_add_one _)
  have ht : ∀ᶠ y in 𝓝[≠] x, |slope AbsoluteRootSineCurve x y| < M := by
    filter_upwards [hs] with y hy
    apply lt_of_le_of_lt _ hy
    rw [slope_def_field, slope_def_field, abs_div, abs_div]
    exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le _ _) (abs_nonneg _)
  exact ⟨M, by unfold M; positivity, fun _ hm => ⟨steep_cross13 hs hm, steep_cross13 ht hm⟩⟩

abbrev AllSufficientlySteepLinesCrossEitherCurveAwayFromZero := @example_13_115_away

end Bruckner.ElementaryRealAnalysis.Chapter13
