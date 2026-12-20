import Hunter.AnIntroductionToRealAnalysis.Chapter02.Counterexamples
import Mathlib.Topology.Order.Compact

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter02

open Filter Set Topology Chapter01

variable {A : Set ℝ} {c L M : ℝ} {f : ℝ → ℝ}

theorem proposition_2_18 (hc : c ∈ derivedSet A)
    (h : Tendsto f (approach A c) (𝓝 L)) (h' : Tendsto f (approach A c) (𝓝 M)) : L = M :=
  tendsto_nhds_unique' (approach_neBot.mpr hc) h h'

abbrev UniqueDeletedLimit := @proposition_2_18

theorem p020_l39 (hc : c ∉ derivedSet A) (f : ℝ → ℝ) (L : ℝ) :
    Tendsto f (approach A c) (𝓝 L) := by
  rw [not_neBot.mp (mt approach_neBot.mp hc)]
  exact tendsto_bot

abbrev VacuousAtNonaccumulation := @p020_l39

abbrev definition_2_19 (f : ℝ → ℝ) (B : Set ℝ) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ B, |f x| ≤ K

abbrev BoundedOnDomain := definition_2_19

theorem p020_l47 (f : ℝ → ℝ) (B : Set ℝ) :
    BoundedOnDomain f B ↔ TwoSidedBounds (f '' B) := by
  rw [p005_l16]
  constructor
  · rintro ⟨K, _, h⟩
    exact ⟨K, by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩
  · rintro ⟨K, h⟩
    exact ⟨max 0 K, le_max_left _ _, fun x hx =>
      (h _ (mem_image_of_mem f hx)).trans (le_max_right _ _)⟩

abbrev BoundedImageCriterion := p020_l47

theorem example_2_20 :
    ¬ BoundedOnDomain (fun x => 1 / x) (Ioc 0 1) ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 → BoundedOnDomain (fun x => 1 / x) (Icc δ 1)) ∧
    ¬ BoundedOnDomain (fun x => x ^ 2) univ ∧
    ∀ a b : ℝ, BoundedOnDomain (fun x => x ^ 2) (Icc a b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨K, _, h⟩
    obtain ⟨i, hi⟩ := (counting_tendsto.eventually_gt_atTop K).exists
    have hb := h (reciprocal i) ⟨reciprocal_pos i, reciprocal_le_one i⟩
    dsimp only at hb
    rw [p017_l74.1] at hb
    exact hi.not_ge ((le_abs_self _).trans hb)
  · intro δ hδ _
    refine ⟨1 / δ, (one_div_pos.mpr hδ).le, fun x hx => ?_⟩
    rw [abs_of_pos (one_div_pos.mpr (hδ.trans_le hx.1))]
    exact div_le_div_of_nonneg_left zero_le_one hδ hx.1
  · rintro ⟨K, hk, h⟩
    have hb := h (K + 1) (mem_univ _)
    rw [abs_of_nonneg (sq_nonneg _)] at hb
    nlinarith [sq_nonneg K]
  · intro a b
    rw [p020_l47]
    have h : IsCompact ((fun x : ℝ => x ^ 2) '' Icc a b) :=
      isCompact_Icc.image (continuous_id.pow 2)
    exact ⟨h.bddBelow, h.bddAbove⟩

abbrev GlobalAndRestrictedBounds := example_2_20

theorem p021_l06 (hc : c ∈ derivedSet A) (hf : Tendsto f (approach A c) (𝓝 L)) :
    ∃ δ > 0, ∀ x ∈ A, 0 < |x - c| → |x - c| < δ → |f x| < 1 + |L| := by
  obtain ⟨δ, hd, h⟩ := (definition_2_1 hc f L).mp hf 1 zero_lt_one
  refine ⟨δ, hd, fun x hx hn hl => ?_⟩
  calc
    |f x| = |(f x - L) + L| := by rw [sub_add_cancel]
    _ ≤ |f x - L| + |L| := abs_add_le _ _
    _ < 1 + |L| := by linarith [h x hx hn hl]

abbrev LocalUnitErrorBound := @p021_l06

theorem proposition_2_21 (hc : c ∈ derivedSet A) (hf : Tendsto f (approach A c) (𝓝 L)) :
    ∃ U ∈ 𝓝[≠] c, c ∉ U ∧ BoundedOnDomain f (A ∩ U) := by
  obtain ⟨δ, hd, h⟩ := p021_l06 hc hf
  refine ⟨Metric.ball c δ ∩ {c}ᶜ, inter_mem (mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds c hd)) self_mem_nhdsWithin, fun hx => hx.2 (mem_singleton c),
    1 + |L|, by positivity, fun x hx => ?_⟩
  have hl := Metric.mem_ball.mp hx.2.1
  rw [Real.dist_eq] at hl
  exact (h x hx.1 (abs_pos.mpr (sub_ne_zero.mpr hx.2.2)) hl).le

abbrev LocalBoundOnDeletedNeighborhood := @proposition_2_21

end Hunter.AnIntroductionToRealAnalysis.Chapter02
