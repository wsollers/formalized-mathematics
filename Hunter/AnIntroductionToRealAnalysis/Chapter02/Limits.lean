import Hunter.AnIntroductionToRealAnalysis.Chapter01.DerivedSets
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter02

open Filter Set Topology Chapter01

abbrev approach (A : Set ℝ) (c : ℝ) := 𝓝[A \ {c}] c

variable {A : Set ℝ} {c L : ℝ} {f g : ℝ → ℝ}

lemma approach_neBot : (approach A c).NeBot ↔ c ∈ derivedSet A :=
  (accPt_principal_iff_clusterPt (x := c) (C := A)).symm

lemma eventually_approach {P : ℝ → Prop} :
    (∀ᶠ x in approach A c, P x) ↔
      ∃ δ > 0, ∀ x ∈ A, 0 < |x - c| → |x - c| < δ → P x := by
  change {x | P x} ∈ 𝓝[A \ {c}] c ↔ _
  rw [Metric.mem_nhdsWithin_iff]
  simp only [subset_def, mem_inter_iff, Metric.mem_ball, Real.dist_eq, Set.mem_sdiff,
    mem_singleton_iff, mem_setOf_eq, abs_pos, sub_ne_zero]
  constructor
  · rintro ⟨δ, hd, h⟩
    exact ⟨δ, hd, fun x hx hn hl => h x ⟨hl, hx, hn⟩⟩
  · rintro ⟨δ, hd, h⟩
    exact ⟨δ, hd, fun x hx => h x hx.2.1 hx.2.2 hx.1⟩

theorem definition_2_1 (_hc : c ∈ derivedSet A) (f : ℝ → ℝ) (L : ℝ) :
    Tendsto f (approach A c) (𝓝 L) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, 0 < |x - c| → |x - c| < δ → |f x - L| < ε := by
  simp only [Metric.tendsto_nhds, eventually_approach, Real.dist_eq]

abbrev DeletedLimitCriterion := @definition_2_1

theorem p015_l14 (h : EqOn f g (A \ {c})) :
    Tendsto f (approach A c) (𝓝 L) ↔ Tendsto g (approach A c) (𝓝 L) :=
  tendsto_congr' (eventuallyEq_nhdsWithin_of_eqOn h)

abbrev InsensitivityToMissingValues := @p015_l14

theorem p015_l15 (A : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) :
    Tendsto f (approach A c) (𝓝 L) ↔
      Tendsto (fun x => |f x - L|) (approach A c) (𝓝 0) := by
  simpa only [Real.dist_eq] using
    (tendsto_iff_dist_tendsto_zero (x := approach A c) (f := f) (a := L))

abbrev VanishingAbsoluteError := p015_l15

def radicalDomain : Set ℝ := Ici (0 : ℝ) \ {9}
def radicalRatio (x : ℝ) := (x - 9) / (Real.sqrt x - 3)

theorem p015_l28 {x : ℝ} (hx : x ∈ radicalDomain) :
    radicalRatio x = Real.sqrt x + 3 ∧
    |radicalRatio x - 6| = |(x - 9) / (Real.sqrt x + 3)| ∧
    |radicalRatio x - 6| ≤ |x - 9| / 3 := by
  have hsq := Real.sq_sqrt (show 0 ≤ x from hx.1)
  have hp := Real.sqrt_nonneg x
  have hn : Real.sqrt x - 3 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at hsq
    exact hx.2 (show x = 9 by linarith)
  have he : radicalRatio x = Real.sqrt x + 3 := by
    rw [radicalRatio, div_eq_iff hn]
    nlinarith
  have he' : radicalRatio x - 6 = (x - 9) / (Real.sqrt x + 3) := by
    rw [he, eq_div_iff (by linarith : Real.sqrt x + 3 ≠ 0)]
    nlinarith
  refine ⟨he, congrArg abs he', ?_⟩
  rw [he', abs_div, abs_of_pos (show 0 < Real.sqrt x + 3 by linarith)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)

abbrev RadicalRatioEstimate := @p015_l28

theorem example_2_2 :
    (9 : ℝ) ∈ derivedSet radicalDomain ∧
      Tendsto radicalRatio (approach radicalDomain 9) (𝓝 6) := by
  have hc : (9 : ℝ) ∈ derivedSet radicalDomain := by
    refine (definition_1_28 _ _).mpr fun r hr => ⟨9 + r / 2, ?_, by linarith, ?_⟩
    · exact ⟨show 0 ≤ 9 + r / 2 by linarith, show 9 + r / 2 ≠ 9 by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  refine ⟨hc, (definition_2_1 hc _ _).mpr fun ε hε =>
    ⟨3 * ε, by linarith, fun x hx _ hδ => ?_⟩⟩
  exact (p015_l28 hx).2.2.trans_lt (by linarith)

abbrev RemovableRadicalLimit := example_2_2

theorem p016_l05 (c : ℝ) (U : Set ℝ) :
    U ∈ 𝓝[≠] c ↔ ∃ δ > 0, Ioo (c - δ) c ∪ Ioo c (c + δ) ⊆ U := by
  rw [Metric.mem_nhdsWithin_iff]
  have h (δ : ℝ) :
      Metric.ball c δ ∩ {c}ᶜ = Ioo (c - δ) c ∪ Ioo c (c + δ) := by
    ext x
    simp only [mem_inter_iff, Metric.mem_ball, Real.dist_eq, abs_lt, mem_compl_iff,
      mem_singleton_iff, mem_union, mem_Ioo]
    constructor
    · rintro ⟨⟨ha, hb⟩, hn⟩
      rcases lt_or_gt_of_ne hn with h | h
      · exact Or.inl ⟨by linarith, h⟩
      · exact Or.inr ⟨h, by linarith⟩
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact ⟨⟨by linarith, by linarith⟩, hb.ne⟩
      · exact ⟨⟨by linarith, by linarith⟩, ha.ne'⟩
  simp only [h]

abbrev TwoOpenWings := p016_l05

theorem p016_l08_counterexample (c : ℝ) :
    (univ : Set ℝ) ∈ 𝓝[≠] c ∧ ¬ ∃ V ∈ 𝓝 c, univ = V \ {c} := by
  refine ⟨univ_mem, ?_⟩
  rintro ⟨V, _, h⟩
  have : c ∈ V \ {c} := h ▸ mem_univ c
  exact this.2 (mem_singleton c)

abbrev PuncturedSupersetMayContainCenter := p016_l08_counterexample

theorem p016_l08_corrected (c : ℝ) (U : Set ℝ) :
    (U ∈ 𝓝[≠] c ∧ c ∉ U) ↔ ∃ V ∈ 𝓝 c, U = V \ {c} := by
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨insert c U, ?_, ?_⟩
    · rw [nhdsWithin, mem_inf_principal] at h
      apply mem_of_superset h
      intro x hx
      by_cases e : x = c
      · exact Or.inl e
      · exact Or.inr (hx e)
    · ext x
      simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
      by_cases e : x = c <;> simp [e, hn]
  · rintro ⟨V, hV, rfl⟩
    refine ⟨?_, fun h => h.2 (mem_singleton c)⟩
    exact inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin

abbrev ExactDeletionCharacterization := p016_l08_corrected

lemma approach_eq (A : Set ℝ) (c : ℝ) : approach A c = 𝓝[≠] c ⊓ 𝓟 A := by
  rw [approach, sdiff_eq, inter_comm, nhdsWithin_inter']

theorem definition_2_3 (_hc : c ∈ derivedSet A) (f : ℝ → ℝ) (L : ℝ) :
    Tendsto f (approach A c) (𝓝 L) ↔
      ∀ V ∈ 𝓝 L, ∃ U ∈ 𝓝[≠] c, MapsTo f (A ∩ U) V := by
  rw [approach_eq]
  constructor
  · intro h V hV
    have hs : f ⁻¹' V ∈ 𝓝[≠] c ⊓ 𝓟 A := h hV
    exact ⟨{x | x ∈ A → f x ∈ V}, mem_inf_principal.mp hs, fun _ hx => hx.2 hx.1⟩
  · intro h V hV
    obtain ⟨U, hU, hm⟩ := h V hV
    change f ⁻¹' V ∈ 𝓝[≠] c ⊓ 𝓟 A
    exact mem_inf_principal.mpr (mem_of_superset hU fun _ hx hA => hm ⟨hA, hx⟩)

abbrev NeighborhoodLimitCriterion := @definition_2_3

theorem p016_l39 (hc : c ∈ derivedSet A) (h : ¬ Tendsto f (approach A c) (𝓝 L)) :
    ∃ ε > 0, ∃ u : ℕ → ℝ, (∀ i, u i ∈ A ∧ 0 < |u i - c| ∧
        |u i - c| < reciprocal i ∧ ε ≤ |f (u i) - L|) ∧
      Tendsto u atTop (𝓝 c) ∧ ¬ Tendsto (f ∘ u) atTop (𝓝 L) := by
  rw [definition_2_1 hc] at h
  push Not at h
  obtain ⟨ε, he, bad⟩ := h
  choose u hu using fun i => bad (reciprocal i) (reciprocal_pos i)
  refine ⟨ε, he, u, hu, Metric.tendsto_nhds.mpr ?_, fun ht => ?_⟩
  · intro r hr
    filter_upwards [reciprocal_tendsto.eventually (gt_mem_nhds hr)] with i hi
    rw [Real.dist_eq]
    exact (hu i).2.2.1.trans hi
  · obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.mp ht ε he).exists
    rw [Real.dist_eq] at hi
    exact (hu i).2.2.2.not_gt hi

abbrev ShrinkingBadSequence := @p016_l39

abbrev approachesIn (A : Set ℝ) (c : ℝ) (u : ℕ → ℝ) :=
  (∀ i, u i ∈ A ∧ u i ≠ c) ∧ Tendsto u atTop (𝓝 c)

theorem theorem_2_4 (hc : c ∈ derivedSet A) (f : ℝ → ℝ) (L : ℝ) :
    Tendsto f (approach A c) (𝓝 L) ↔
      ∀ u, approachesIn A c u → Tendsto (f ∘ u) atTop (𝓝 L) := by
  constructor
  · rintro h u ⟨hu, ht⟩
    exact h.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hu⟩)
  · intro h
    by_contra hn
    obtain ⟨_, _, u, hu, ht, hf⟩ := p016_l39 hc hn
    exact hf (h u ⟨fun i => ⟨(hu i).1, sub_ne_zero.mp (abs_pos.mp (hu i).2.1)⟩, ht⟩)

abbrev SequentialLimitTest := @theorem_2_4

theorem corollary_2_5 (hc : c ∈ derivedSet A)
    (h : (∃ u v a b, approachesIn A c u ∧ approachesIn A c v ∧
        Tendsto (f ∘ u) atTop (𝓝 a) ∧ Tendsto (f ∘ v) atTop (𝓝 b) ∧ a ≠ b) ∨
      (∃ u, approachesIn A c u ∧ ¬ ∃ a, Tendsto (f ∘ u) atTop (𝓝 a))) :
    ¬ ∃ L, Tendsto f (approach A c) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have ht := (theorem_2_4 hc f L).mp hL
  rcases h with ⟨u, v, a, b, hu, hv, ha, hb, ne⟩ | ⟨u, hu, hn⟩
  · exact ne ((tendsto_nhds_unique ha (ht u hu)).trans (tendsto_nhds_unique (ht v hv) hb))
  · exact hn ⟨L, ht u hu⟩

abbrev SequentialNonexistence := @corollary_2_5

end Hunter.AnIntroductionToRealAnalysis.Chapter02
