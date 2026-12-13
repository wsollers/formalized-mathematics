import Bruckner.ElementaryRealAnalysis.Chapter05.IntermediateValues
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitComposition
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitDomains
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitSides
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Prod
import Mathlib.Topology.Order.Bornology

/-! §5.4.1. Reciprocal oscillations and the intermediate value property.
On intervals missing zero, ordinary continuity suffices. At zero the
argument uses levels attained at arbitrarily large positive phases. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Real Topology

noncomputable section

private theorem strictCrossing {f : ℝ → ℝ} {a b d : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hd : d ∈ uIoo (f a) (f b)) :
    ∃ c ∈ Ioo a b, f c = d := by
  rcases le_total (f a) (f b) with h | h
  · rw [uIoo_of_le h] at hd
    exact intermediate_value_Ioo hab hf hd
  · rw [uIoo_of_ge h] at hd
    exact intermediate_value_Ioo' hab hf hd

private theorem continuousAfterIVP {I : Set ℝ} {f g : ℝ → ℝ}
    (hf : IntermediateValueOn f I) (hg : Continuous g) :
    IntermediateValueOn (g ∘ f) I := by
  intro a ha b hb hab d hd
  change d ∈ uIoo (g (f a)) (g (f b)) at hd
  have ht : ∃ t ∈ uIoo (f a) (f b), g t = d := by
    rcases le_total (f a) (f b) with h | h
    · rw [uIoo_of_le h]
      exact strictCrossing h hg.continuousOn hd
    · rw [uIoo_of_ge h]
      rw [uIoo_comm] at hd
      exact strictCrossing h hg.continuousOn hd
  obtain ⟨t, ht, htd⟩ := ht
  obtain ⟨c, hc, hct⟩ := hf a ha b hb hab t ht
  exact ⟨c, hc, (congrArg g hct).trans htd⟩

-- Totalized division gives the specified value at the origin.
def example_5_28_f (x : ℝ) : ℝ := Real.sin (1 / x)
abbrev ReciprocalSine := example_5_28_f

private theorem reciprocalSineContinuous {S : Set ℝ} (hS : (0 : ℝ) ∉ S) :
    ContinuousOn ReciprocalSine S := by
  have h : ContinuousOn (fun x : ℝ => 1 / x) S :=
    continuousOn_const.div continuousOn_id fun x hx => show x ≠ 0 from fun hx0 => hS (hx0 ▸ hx)
  exact Real.continuous_sin.comp_continuousOn' h

private theorem sineLevelRight {d b : ℝ} (hd : d ∈ Icc (-1 : ℝ) 1) (hb : 0 < b)
    (M : ℝ) : ∃ x ∈ Ioo 0 b, ReciprocalSine x = d ∧ M < 1 / x := by
  rw [← Real.range_sin] at hd
  obtain ⟨u, hu⟩ := hd
  obtain ⟨n, hn⟩ := exists_nat_gt ((max (1 / b) M - u) / (2 * π))
  let t : ℝ := u + n * (2 * π)
  have ht : max (1 / b) M < t := by
    dsimp [t]
    linarith [(div_lt_iff₀ (show 0 < 2 * π by positivity)).mp hn]
  have hb' := (le_max_left _ _).trans_lt ht
  have ht0 := (one_div_pos.mpr hb).trans hb'
  refine ⟨1 / t, ⟨one_div_pos.mpr ht0, (one_div_lt ht0 hb).mpr hb'⟩, ?_, ?_⟩
  · change Real.sin (1 / (1 / t)) = d
    rw [one_div_one_div]
    exact (Real.sin_add_nat_mul_two_pi u n).trans hu
  · rw [one_div_one_div]
    exact (le_max_right _ _).trans_lt ht

private theorem sineExtensionIVP {f : ℝ → ℝ} (h₀ : f 0 ∈ Icc (-1 : ℝ) 1)
    (hf : ∀ x ≠ 0, f x = ReciprocalSine x) :
    IntermediateValueOn f (Set.univ : Set ℝ) := by
  intro a _ b _ hab d hd
  by_cases h : (0 : ℝ) ∈ Icc a b
  · have hr (x : ℝ) : f x ∈ Icc (-1 : ℝ) 1 := by
      by_cases hx : x = 0
      · rwa [hx]
      rw [hf x hx]
      exact Real.sin_mem_Icc _
    have hlevel := uIoo_subset_Ioo (hr a) (hr b) hd
    rcases lt_or_ge 0 b with hb | hb
    · obtain ⟨x, hx, hxd, _⟩ := sineLevelRight (mem_Icc_of_Ioo hlevel) hb 0
      exact ⟨x, ⟨h.1.trans_lt hx.1, hx.2⟩, (hf x hx.1.ne').trans hxd⟩
    · have hn : -d ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [hlevel.2], by linarith [hlevel.1]⟩
      obtain ⟨x, hx, hxd, _⟩ := sineLevelRight hn (neg_pos.mpr (hab.trans_le hb)) 0
      refine ⟨-x, ⟨by linarith [hx.2], (neg_neg_of_pos hx.1).trans_le h.2⟩, ?_⟩
      rw [hf _ (neg_ne_zero.mpr hx.1.ne')]
      change Real.sin (1 / -x) = d
      change Real.sin (1 / x) = -d at hxd
      rw [div_neg_eq_neg_div, Real.sin_neg, hxd, neg_neg]
  · refine strictCrossing hab.le ((reciprocalSineContinuous h).congr ?_) hd
    exact fun x hx => hf x (fun hx0 => h (hx0 ▸ hx))

theorem example_5_28 :
    ReciprocalSine 0 = 0 ∧ (∀ x ≠ 0, ReciprocalSine x = Real.sin x⁻¹) ∧
      IntermediateValueOn ReciprocalSine (Set.univ : Set ℝ) := by
  have h₀ : ReciprocalSine 0 = 0 := by simp [ReciprocalSine, example_5_28_f]
  refine ⟨h₀, fun x _ => by simp [ReciprocalSine, example_5_28_f, one_div], ?_⟩
  exact sineExtensionIVP (by rw [h₀]; norm_num) fun _ _ => rfl

abbrev ReciprocalSineHasIntermediateValues := example_5_28

theorem p328_l22 (U : Set ℝ) (hU : U ∈ 𝓝 (0 : ℝ)) (d : ℝ) (hd : d ∈ Icc (-1 : ℝ) 1) :
    {x ∈ U | ReciprocalSine x = d}.Infinite := by
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  let S := {x ∈ Ioo (0 : ℝ) b | ReciprocalSine x = d}
  have hS : S.Infinite := by
    intro hfin
    obtain ⟨x, hx, hxd, _⟩ := sineLevelRight hd hab.2 0
    obtain ⟨m, hm, hmin⟩ := Set.exists_min_image S id hfin ⟨x, hx, hxd⟩
    obtain ⟨y, hy, hyd, _⟩ := sineLevelRight hd hm.1.1 0
    exact (not_lt_of_ge (hmin y ⟨⟨hy.1, hy.2.trans hm.1.2⟩, hyd⟩)) hy.2
  refine Set.Infinite.mono ?_ hS
  exact fun _ hx => ⟨hsub ⟨hab.1.trans hx.1.1, hx.1.2⟩, hx.2⟩

abbrev EverySineLevelRecursInfinitelyNearZero := p328_l22

-- On either side, a level strictly separating the limit from the center
-- value would have to be both avoided and attained arbitrarily near it.
private theorem sideLimitOfIVP {I S : Set ℝ} {f : ℝ → ℝ} {x L : ℝ}
    (hf : IntermediateValueOn f I) (hx : x ∈ I)
    (hs : ∀ y ∈ S, y ∈ I ∧ x ≠ y ∧ uIoo x y ⊆ S)
    (hne : (𝓝[S] x).NeBot) (hl : Tendsto f (𝓝[S] x) (𝓝 L)) : f x = L := by
  haveI := hne
  by_contra h
  obtain ⟨d, hd⟩ := nonempty_uIoo.mpr h
  have he : ∀ᶠ y in 𝓝[S] x, d ∈ uIoo (f x) (f y) := by
    rcases le_total (f x) L with hxl | hxl
    · rw [uIoo_of_le hxl] at hd
      exact ((tendsto_order.mp hl).1 d hd.2).mono fun _ hy => Ioo_subset_uIoo ⟨hd.1, hy⟩
    · rw [uIoo_of_ge hxl] at hd
      exact ((tendsto_order.mp hl).2 d hd.1).mono fun _ hy => Ioo_subset_uIoo' ⟨hy, hd.2⟩
  obtain ⟨a, b, hx', hsub⟩ := (eventually_nhdsWithin_iff.mp he).exists_Ioo_subset
  have hn : ∀ᶠ y in 𝓝[S] x, y ∈ Ioo a b :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx'.1 hx'.2)
  obtain ⟨y, hy', hy⟩ := (hn.and self_mem_nhdsWithin).exists
  obtain ⟨hyI, hxy, hstay⟩ := hs y hy
  have hd' : d ∈ uIoo (f x) (f y) := hsub hy' hy
  have hc : ∃ c ∈ uIoo x y, f c = d := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · rw [uIoo_of_lt hlt]
      exact hf x hx y hyI hlt d hd'
    · rw [uIoo_of_gt hgt]
      rw [uIoo_comm] at hd'
      exact hf y hyI x hx hgt d hd'
  obtain ⟨c, hc, hcd⟩ := hc
  have hcut : d ∈ uIoo (f x) (f c) :=
    hsub (uIoo_subset_Ioo (mem_Icc_of_Ioo hx') (mem_Icc_of_Ioo hy') hc) (hstay hc)
  rw [hcd] at hcut
  simpa using hcut

theorem p328_l24 {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ} (hf : IntermediateValueOn f I)
    {x : ℝ} (hx : x ∈ I) (d : ℝ) : ¬ HasSignedJump I f x d := by
  rintro ⟨hr, hl, R, L, hR, hL, hne, _⟩
  have right : f x = R := by
    refine sideLimitOfIVP hf hx ?_ hr hR
    rintro y ⟨hy, hxy⟩
    have h : x < y := hxy
    refine ⟨hy, h.ne, ?_⟩
    rw [uIoo_of_lt h]
    exact fun _ hc => ⟨hI.out hx hy (mem_Icc_of_Ioo hc), hc.1⟩
  have left : f x = L := by
    refine sideLimitOfIVP hf hx ?_ hl hL
    rintro y ⟨hy, hyx⟩
    have h : y < x := hyx
    refine ⟨hy, h.ne', ?_⟩
    rw [uIoo_of_gt h]
    exact fun _ hc => ⟨hI.out hy hx (mem_Icc_of_Ioo hc), hc.2⟩
  exact hne (right.symm.trans left)

abbrev IntermediateValuesRuleOutSignedJumps := @p328_l24

abbrev p328_l30 := p315_l18
abbrev LimitCriterionForPointContinuity := p328_l30

theorem figure_5_4 :
    (Icc (-(π / 8)) (π / 8)).graphOn ReciprocalSine =
      {p : ℝ × ℝ | p.1 ∈ Icc (-(π / 8)) (π / 8) ∧
        ((p.1 = 0 ∧ p.2 = 0) ∨ (p.1 ≠ 0 ∧ p.2 = Real.sin p.1⁻¹))} := by
  ext p
  rw [mem_graphOn, mem_setOf_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · intro he
    by_cases h : p.1 = 0
    · exact Or.inl ⟨h, by rw [← he, h, example_5_28.1]⟩
    · exact Or.inr ⟨h, he.symm.trans (example_5_28.2.1 _ h)⟩
  · rintro (⟨h, he⟩ | ⟨h, he⟩)
    · rw [h, he, example_5_28.1]
    · exact (example_5_28.2.1 _ h).trans he.symm

abbrev ReciprocalSineGraphOnSymmetricEighthPiInterval := figure_5_4

theorem p329_l05 :
    ReciprocalSine 0 = 0 ∧ (¬ ∃ L : ℝ, Tendsto ReciprocalSine (𝓝[≠] 0) (𝓝 L)) ∧
      ¬ ContinuousAt ReciprocalSine 0 := by
  have hl : ¬ ∃ L : ℝ, Tendsto ReciprocalSine (𝓝[≠] 0) (𝓝 L) := by
    rintro ⟨L, hL⟩
    exact exercise_5_1_10.2 ⟨L, hL.mono_left (nhdsWithin_mono 0 fun _ hx => hx.2)⟩
  exact ⟨example_5_28.1, hl, fun hc => hl ⟨_, (p328_l30 _ _).mp hc⟩⟩

abbrev ReciprocalSineDiscontinuousAtZero := p329_l05

theorem p329_l08 {A : Set ℝ} {f g : ℝ → ℝ} (hf : ContinuousOn f A) (hg : ContinuousOn g A) :
    ContinuousOn (f + g) A ∧ ContinuousOn (f * g) A := by
  exact ⟨hf.add hg, hf.mul hg⟩

abbrev ContinuousFunctionsClosedUnderSumAndProduct := @p329_l08

def exercise_5_4_1_g (x : ℝ) : ℝ := if x = 0 then 1 else -ReciprocalSine x
abbrev ModifiedNegativeSine := exercise_5_4_1_g

private theorem spikeMissesHalf {f : ℝ → ℝ} (h₀ : f 0 = 1) (hn : ∀ x ≠ 0, f x ≤ 0) :
    ¬ IntermediateValueOn f (Set.univ : Set ℝ) := by
  intro hf
  have hd : (1 / 2 : ℝ) ∈ uIoo (f 0) (f 1) := by
    rw [h₀, uIoo_of_ge ((hn 1 one_ne_zero).trans zero_le_one)]
    exact ⟨by linarith [hn 1 one_ne_zero], by norm_num⟩
  obtain ⟨x, hx, hxd⟩ := hf 0 (mem_univ _) 1 (mem_univ _) zero_lt_one _ hd
  linarith [hn x hx.1.ne']

theorem exercise_5_4_1 :
    IntermediateValueOn ReciprocalSine (Set.univ : Set ℝ) ∧
    IntermediateValueOn ModifiedNegativeSine (Set.univ : Set ℝ) ∧
    ¬ IntermediateValueOn (ReciprocalSine + ModifiedNegativeSine) (Set.univ : Set ℝ) := by
  refine ⟨example_5_28.2.2, ?_, ?_⟩
  · let f : ℝ → ℝ := fun x => if x = 0 then -1 else ReciprocalSine x
    have hf : IntermediateValueOn f (Set.univ : Set ℝ) :=
      sineExtensionIVP (by norm_num [f]) fun x hx => if_neg hx
    have heq : ModifiedNegativeSine = (fun t : ℝ => -t) ∘ f := by
      funext x
      by_cases h : x = 0 <;> simp [ModifiedNegativeSine, exercise_5_4_1_g, f, h]
    rw [heq]
    exact continuousAfterIVP hf continuous_id.neg
  · apply spikeMissesHalf
    · simp [ModifiedNegativeSine, exercise_5_4_1_g, example_5_28.1]
    · intro x hx
      simp [ModifiedNegativeSine, exercise_5_4_1_g, hx]

abbrev IntermediateValuesCanFailForASum := exercise_5_4_1

theorem exercise_5_4_2 :
    ∃ f g : ℝ → ℝ, IntermediateValueOn f (Set.univ : Set ℝ) ∧
      IntermediateValueOn g (Set.univ : Set ℝ) ∧
      ¬ IntermediateValueOn (f * g) (Set.univ : Set ℝ) := by
  let f : ℝ → ℝ := fun x => if x = 0 then 1 else ReciprocalSine x
  refine ⟨f, ModifiedNegativeSine, sineExtensionIVP (by norm_num [f]) (fun x hx => if_neg hx),
    exercise_5_4_1.2.1, spikeMissesHalf ?_ ?_⟩
  · simp [f, ModifiedNegativeSine, exercise_5_4_1_g]
  · intro x hx
    change f x * ModifiedNegativeSine x ≤ 0
    simp only [f, ModifiedNegativeSine, exercise_5_4_1_g, if_neg hx, mul_neg]
    exact neg_nonpos.mpr (mul_self_nonneg _)

abbrev IntermediateValuesCanFailForAProduct := exercise_5_4_2

def exercise_5_4_3_h (x : ℝ) : ℝ := (1 / x) * ReciprocalSine x
abbrev AmplifiedReciprocalSine := exercise_5_4_3_h

private theorem amplifiedContinuous {a b : ℝ} (ha : 0 < a) :
    ContinuousOn AmplifiedReciprocalSine (Icc a b) := by
  have h : ContinuousOn (fun x : ℝ => 1 / x) (Icc a b) :=
    continuousOn_const.div continuousOn_id fun _ hx => (ha.trans_le hx.1).ne'
  exact h.mul (reciprocalSineContinuous fun hx => ha.not_ge hx.1)

private theorem amplifiedHits {b : ℝ} (hb : 0 < b) (d : ℝ) :
    ∃ c ∈ Ioo 0 b, AmplifiedReciprocalSine c = d := by
  obtain ⟨x, hx, hxs, hx'⟩ := sineLevelRight (d := 1) (by norm_num) hb d
  obtain ⟨y, hy, hys, hy'⟩ := sineLevelRight (d := -1) (by norm_num) hx.1 (-d)
  have hl : AmplifiedReciprocalSine y < d := by
    change 1 / y * ReciprocalSine y < d
    rw [hys, mul_neg_one]
    linarith
  have hu : d < AmplifiedReciprocalSine x := by
    change d < 1 / x * ReciprocalSine x
    rwa [hxs, mul_one]
  obtain ⟨c, hc, hcd⟩ := intermediate_value_Ioo hy.2.le (amplifiedContinuous hy.1)
    (show d ∈ Ioo (AmplifiedReciprocalSine y) (AmplifiedReciprocalSine x) from ⟨hl, hu⟩)
  exact ⟨c, ⟨hy.1.trans hc.1, hc.2.trans hx.2⟩, hcd⟩

theorem exercise_5_4_3 :
    AmplifiedReciprocalSine 0 = 0 ∧
    (∀ x ≠ 0, AmplifiedReciprocalSine x = x⁻¹ * Real.sin x⁻¹) ∧
    IntermediateValueOn AmplifiedReciprocalSine (Icc 0 1) ∧
    ¬ Bornology.IsBounded (AmplifiedReciprocalSine '' Icc 0 1) := by
  refine ⟨by simp [AmplifiedReciprocalSine, exercise_5_4_3_h], ?_, ?_, ?_⟩
  · intro x hx
    change 1 / x * ReciprocalSine x = _
    rw [one_div, example_5_28.2.1 x hx]
  · intro a ha b _ hab d hd
    rcases ha.1.eq_or_lt with h | h
    · subst a
      exact amplifiedHits hab d
    · exact strictCrossing hab.le (amplifiedContinuous h) hd
  · intro hb
    obtain ⟨M, hM⟩ := hb.bddAbove
    obtain ⟨c, hc, hcd⟩ := amplifiedHits zero_lt_one (M + 1)
    have : M + 1 ≤ M := hM ⟨c, mem_Icc_of_Ioo hc, hcd⟩
    linarith

abbrev UnboundedIntermediateValuesOnUnitInterval := exercise_5_4_3

theorem p330_l15 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Bornology.IsBounded (f '' Icc 0 1) := by
  exact (isCompact_Icc.image_of_continuousOn hf).isBounded

abbrev ContinuousImageOfUnitIntervalIsBounded := @p330_l15

theorem exercise_5_4_4 :
    ∃ f : ℝ → ℝ, IntermediateValueOn f (Icc 0 1) ∧ Bornology.IsBounded (f '' Icc 0 1) ∧
      ¬ ∃ m, IsGreatest (f '' Icc 0 1) m := by
  refine ⟨Real.arctan ∘ AmplifiedReciprocalSine,
    continuousAfterIVP exercise_5_4_3.2.2.1 Real.continuous_arctan, ?_, ?_⟩
  · refine (Metric.isBounded_Icc (-(π / 2)) (π / 2)).subset ?_
    rintro _ ⟨x, _, rfl⟩
    exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  · rintro ⟨_, ⟨x, _, rfl⟩, hmax⟩
    obtain ⟨y, hy, hy'⟩ := amplifiedHits zero_lt_one (AmplifiedReciprocalSine x + 1)
    have hxy : AmplifiedReciprocalSine x < AmplifiedReciprocalSine y := by
      rw [hy']
      exact lt_add_one _
    exact (Real.arctan_strictMono hxy).not_ge (hmax ⟨y, mem_Icc_of_Ioo hy, rfl⟩)

abbrev BoundedIntermediateValuesWithoutMaximum := exercise_5_4_4

end

end Bruckner.ElementaryRealAnalysis.Chapter05
