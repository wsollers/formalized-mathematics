import Hunter.AnIntroductionToRealAnalysis.Chapter02.Bounds

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter02

open Filter Set Topology Chapter01

variable {A : Set ℝ} {c L M : ℝ} {f g h : ℝ → ℝ}

theorem p021_l38 {a b ε : ℝ} (ha : |a - L| < ε / 2) (hb : |b - M| < ε / 2) :
    |a + b - (L + M)| ≤ |a - L| + |b - M| ∧ |a - L| + |b - M| < ε := by
  rw [show a + b - (L + M) = (a - L) + (b - M) by ring]
  exact ⟨abs_add_le _ _, by linarith⟩

abbrev AdditionErrorBudget := @p021_l38

theorem p021_l44 {a b ε K : ℝ} (he : 0 < ε) (hk : 0 < K) (hK : |b| ≤ K)
    (ha : |a - L| < ε / (2 * K)) (hb : |b - M| < ε / (2 * |L| + 1)) :
    |a * b - L * M| ≤ |a - L| * |b| + |L| * |b - M| ∧
    |a - L| * |b| + |L| * |b - M| < ε / (2 * K) * K + |L| * (ε / (2 * |L| + 1)) ∧
    ε / (2 * K) * K + |L| * (ε / (2 * |L| + 1)) < ε := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show a * b - L * M = (a - L) * b + L * (b - M) by ring]
    simpa only [abs_mul] using abs_add_le ((a - L) * b) (L * (b - M))
  · exact add_lt_add_of_lt_of_le
      ((mul_le_mul_of_nonneg_left hK (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_right ha hk))
      (mul_le_mul_of_nonneg_left hb.le (abs_nonneg _))
  · have h1 : 2 * (ε / (2 * K) * K) = ε := by
      calc
        _ = ε / (2 * K) * (2 * K) := by ring
        _ = ε := div_mul_cancel₀ _ (by positivity)
    have h2 : 2 * (|L| * (ε / (2 * |L| + 1))) + ε / (2 * |L| + 1) = ε := by
      calc
        _ = ε / (2 * |L| + 1) * (2 * |L| + 1) := by ring
        _ = ε := div_mul_cancel₀ _ (by positivity)
    have hp : 0 < ε / (2 * |L| + 1) := by positivity
    linarith only [h1, h2, hp]

abbrev ProductErrorBudget := @p021_l44

private lemma sum_limit (hc : c ∈ derivedSet A) (hf : Tendsto f (approach A c) (𝓝 L))
    (hg : Tendsto g (approach A c) (𝓝 M)) :
    Tendsto (fun x => f x + g x) (approach A c) (𝓝 (L + M)) := by
  refine (definition_2_1 hc _ _).mpr fun ε he => ?_
  obtain ⟨r, hr, hf'⟩ := (definition_2_1 hc _ _).mp hf (ε / 2) (half_pos he)
  obtain ⟨s, hs, hg'⟩ := (definition_2_1 hc _ _).mp hg (ε / 2) (half_pos he)
  refine ⟨min r s, lt_min hr hs, fun x hx hn hd => ?_⟩
  obtain ⟨h1, h2⟩ := lt_min_iff.mp hd
  obtain ⟨hu, hv⟩ := p021_l38 (hf' x hx hn h1) (hg' x hx hn h2)
  exact hu.trans_lt hv

private lemma product_limit (hc : c ∈ derivedSet A) (hf : Tendsto f (approach A c) (𝓝 L))
    (hg : Tendsto g (approach A c) (𝓝 M)) :
    Tendsto (fun x => f x * g x) (approach A c) (𝓝 (L * M)) := by
  obtain ⟨d, hd, hK⟩ := p021_l06 hc hg
  have hk : 0 < 1 + |M| := by positivity
  refine (definition_2_1 hc _ _).mpr fun ε he => ?_
  obtain ⟨r, hr, hf'⟩ := (definition_2_1 hc _ _).mp hf (ε / (2 * (1 + |M|))) (by positivity)
  obtain ⟨s, hs, hg'⟩ := (definition_2_1 hc _ _).mp hg (ε / (2 * |L| + 1)) (by positivity)
  refine ⟨min d (min r s), lt_min hd (lt_min hr hs), fun x hx hn hδ => ?_⟩
  obtain ⟨h0, h12⟩ := lt_min_iff.mp hδ
  obtain ⟨h1, h2⟩ := lt_min_iff.mp h12
  obtain ⟨hu, hv, hw⟩ := p021_l44 he hk (hK x hx hn h0).le (hf' x hx hn h1) (hg' x hx hn h2)
  exact hu.trans_lt (hv.trans hw)

lemma quotient_domain (hg : Tendsto g (approach A c) (𝓝 M)) (hm : M ≠ 0) :
    approach (A ∩ {x | g x ≠ 0}) c = approach A c := by
  have he : (A ∩ {x | g x ≠ 0}) \ {c} = (A \ {c}) ∩ {x | g x ≠ 0} := by
    ext x
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  unfold approach
  rw [he]
  exact nhdsWithin_inter_of_mem' (hg.eventually_ne hm)

theorem theorem_2_22 (hc : c ∈ derivedSet A) (hf : Tendsto f (approach A c) (𝓝 L))
    (hg : Tendsto g (approach A c) (𝓝 M)) :
    (∀ k : ℝ, Tendsto (fun x => k * f x) (approach A c) (𝓝 (k * L))) ∧
    Tendsto (fun x => f x + g x) (approach A c) (𝓝 (L + M)) ∧
    Tendsto (fun x => f x * g x) (approach A c) (𝓝 (L * M)) ∧
    (M ≠ 0 → (∀ᶠ x in approach A c, g x ≠ 0) ∧ c ∈ derivedSet (A ∩ {x | g x ≠ 0}) ∧
      Tendsto (fun x => f x / g x) (approach (A ∩ {x | g x ≠ 0}) c) (𝓝 (L / M)) ∧
      Tendsto (fun x => f x / g x) (approach A c) (𝓝 (L / M))) := by
  refine ⟨fun k => (tendsto_const_nhds (x := k)).mul hf, sum_limit hc hf hg, product_limit hc hf hg,
    fun hm => ⟨hg.eventually_ne hm, ?_, ?_, hf.div hg hm⟩⟩
  · rw [← approach_neBot, quotient_domain hg hm]
    exact approach_neBot.mpr hc
  · rw [quotient_domain hg hm]
    exact hf.div hg hm

abbrev AlgebraOfDeletedLimits := @theorem_2_22

theorem theorem_2_23 (hc : c ∈ derivedSet A) (hle : ∀ x ∈ A, f x ≤ g x)
    (hf : Tendsto f (approach A c) (𝓝 L)) (hg : Tendsto g (approach A c) (𝓝 M)) : L ≤ M := by
  letI := approach_neBot.mpr hc
  exact le_of_tendsto_of_tendsto hf hg (eventually_nhdsWithin_of_forall fun x hx => hle x hx.1)

abbrev LimitPreservesOrder := @theorem_2_23

theorem p022_l38_counterexample :
    (0 : ℝ) ∈ derivedSet (Ioo 0 1) ∧ ¬ ∃ x ∈ Ioo (0 : ℝ) 1, 0 < |x - 3| ∧ |x - 3| < 1 := by
  constructor
  · rw [(example_1_32 (show (0 : ℝ) < 1 by norm_num)).1]
    exact ⟨le_rfl, zero_le_one⟩
  · rintro ⟨x, hx, _, h⟩
    linarith [hx.2, (abs_lt.mp h).1]

abbrev WrongCenterObstruction := p022_l38_counterexample

theorem p022_l38_corrected (hc : c ∈ derivedSet A) {δ : ℝ} (hd : 0 < δ) :
    ∃ x ∈ A, 0 < |x - c| ∧ |x - c| < δ := by
  obtain ⟨x, hx, hn, hl, hr⟩ := (definition_1_28 _ _).mp hc δ hd
  exact ⟨x, hx, abs_pos.mpr (sub_ne_zero.mpr hn), abs_lt.mpr ⟨by linarith, by linarith⟩⟩

abbrev AccumulationAtCorrectCenter := @p022_l38_corrected

theorem p022_l40_counterexample (L M : ℝ) (h : M < L) :
    0 < (L - M) / 2 ∧ L - M - 2 * ((L - M) / 2) = 0 ∧
      ¬ (0 < L - M - 2 * ((L - M) / 2)) := by
  exact ⟨by linarith, by ring, by linarith⟩

abbrev HalfGapRemainderIsZero := p022_l40_counterexample

theorem p022_l40_corrected {a b : ℝ} (h : M < L) (ha : |a - L| < (L - M) / 2)
    (hb : |b - M| < (L - M) / 2) : 0 < a - b := by
  linarith [(abs_lt.mp ha).1, (abs_lt.mp hb).2]

abbrev StrictErrorsGivePositiveSeparation := @p022_l40_corrected

theorem theorem_2_24 (_hc : c ∈ derivedSet A) (hs : ∀ x ∈ A, f x ≤ g x ∧ g x ≤ h x)
    (hf : Tendsto f (approach A c) (𝓝 L)) (hh : Tendsto h (approach A c) (𝓝 L)) :
    Tendsto g (approach A c) (𝓝 L) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hh
    (eventually_nhdsWithin_of_forall fun x hx => (hs x hx.1).1)
    (eventually_nhdsWithin_of_forall fun x hx => (hs x hx.1).2)

abbrev SqueezeOnDomain := @theorem_2_24

theorem p023_l04 (hc : c ∈ derivedSet A)
    (h : (∀ x ∈ A, 0 ≤ f x ∧ f x ≤ g x) ∨ (∀ x ∈ A, |f x| ≤ g x))
    (hg : Tendsto g (approach A c) (𝓝 0)) : Tendsto f (approach A c) (𝓝 0) := by
  rcases h with h | h
  · exact theorem_2_24 (f := fun _ => 0) hc h tendsto_const_nhds hg
  · have hn : Tendsto (fun x => -g x) (approach A c) (𝓝 0) := by
      simpa only [neg_zero] using hg.neg
    exact theorem_2_24 hc (fun x hx => abs_le.mp (h x hx)) hn hg

abbrev TwoZeroComparisonTests := @p023_l04

theorem example_2_25 :
    (∀ x : ℝ, x ≠ 0 → -1 ≤ wave x ∧ wave x ≤ 1) ∧
    Tendsto (fun _ => (-1 : ℝ)) (approach nonzeroLine 0) (𝓝 (-1)) ∧
    Tendsto (fun _ => (1 : ℝ)) (approach nonzeroLine 0) (𝓝 1) ∧
    ¬ ∃ L, Tendsto wave (approach nonzeroLine 0) (𝓝 L) :=
  ⟨fun _ _ => abs_le.mp (Real.abs_sin_le_one _), tendsto_const_nhds, tendsto_const_nhds,
    example_2_8⟩

abbrev UnequalBoundsDoNotSqueeze := example_2_25

end Hunter.AnIntroductionToRealAnalysis.Chapter02
