import Hunter.AnIntroductionToRealAnalysis.Chapter02.Directions
import Mathlib.Topology.Order.LeftRight

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter02

open Filter Set Topology
open scoped Real

def normalized (x : ℝ) := x / Real.sqrt (1 + x ^ 2)

private lemma normalized_positive {x : ℝ} (hx : 0 < x) :
    1 / Real.sqrt ((x⁻¹) ^ 2 + 1) = normalized x := by
  have he : (x⁻¹) ^ 2 + 1 = (1 + x ^ 2) / x ^ 2 := by
    rw [add_div, div_self (pow_ne_zero 2 hx.ne'), one_div, inv_pow]
  unfold normalized
  rw [he, Real.sqrt_div (show 0 ≤ 1 + x ^ 2 by positivity), Real.sqrt_sq hx.le, one_div_div]

theorem example_2_12 :
    Tendsto normalized atTop (𝓝 1) ∧ Tendsto normalized atBot (𝓝 (-1)) := by
  have h : Tendsto (fun x : ℝ => Real.sqrt ((x⁻¹) ^ 2 + 1)) atTop (𝓝 1) := by
    have ht := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
    simpa using (ht.add_const 1).sqrt
  have hpos : Tendsto normalized atTop (𝓝 1) := by
    have ht : Tendsto (fun x : ℝ => 1 / Real.sqrt ((x⁻¹) ^ 2 + 1)) atTop (𝓝 1) := by
      simpa only [one_div, inv_one] using h.inv₀ one_ne_zero
    exact ht.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx => normalized_positive hx)
  refine ⟨hpos, (hpos.comp tendsto_neg_atBot_atTop).neg.congr fun x => ?_⟩
  simp [normalized, neg_div]

abbrev NormalizedTailLimits := example_2_12

theorem example_2_14 :
    Tendsto (fun x : ℝ => 1 / x ^ 2) (approach nonzeroLine 0) atTop ∧
    Tendsto (fun x : ℝ => 1 / x ^ 2) atTop (𝓝 0) := by
  rw [punctured_line]
  have hs : Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun _ hx =>
      sq_pos_of_ne_zero hx⟩
    have hid : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hid.pow 2
  constructor
  · simpa only [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp hs
  · simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide))

abbrev ReciprocalSquareLimits := example_2_14

theorem example_2_15 :
    Tendsto (fun x : ℝ => 1 / x) (𝓝[>] 0) atTop ∧
    Tendsto (fun x : ℝ => 1 / x) (𝓝[<] 0) atBot := by
  simp only [one_div]
  exact ⟨tendsto_inv_nhdsGT_zero, tendsto_inv_nhdsLT_zero⟩

abbrev ReciprocalSideDivergence := example_2_15

theorem p019_l64 {A : Set ℝ} {c : ℝ} (_hc : c ∈ derivedSet A) (f : ℝ → ℝ) :
    (Tendsto f (rightSide A c) atTop ↔
      ∀ M : ℝ, ∃ δ > 0, ∀ x ∈ A, c < x → x < c + δ → M < f x) ∧
    (Tendsto f (leftSide A c) atBot ↔
      ∀ m : ℝ, ∃ δ > 0, ∀ x ∈ A, c - δ < x → x < c → f x < m) := by
  constructor <;> simp only [strict_top, strict_bot, eventually_right, eventually_left]

abbrev SideEscapeThresholds := @p019_l64

def swings (f : ℝ → ℝ) (F : Filter ℝ) :=
  ∀ M : ℝ, (∃ᶠ x in F, M < f x) ∧ (∃ᶠ x in F, f x < M)

lemma swings.noEscape {F : Filter ℝ} {f : ℝ → ℝ} (h : swings f F) :
    ¬ Tendsto f F atTop ∧ ¬ Tendsto f F atBot ∧ ¬ ∃ L, Tendsto f F (𝓝 L) := by
  refine ⟨fun ht => (h 0).2 ((ht.eventually_ge_atTop 0).mono fun _ hx => hx.not_gt),
    fun ht => (h 0).1 ((ht.eventually_le_atBot 0).mono fun _ hx => hx.not_gt), ?_⟩
  rintro ⟨L, hL⟩
  exact (h (L + 1)).1 ((hL.eventually (gt_mem_nhds (lt_add_one L))).mono fun _ hx => hx.not_gt)

theorem p019_l65 :
    swings (fun x : ℝ => 1 / x) (𝓝[≠] 0) ∧
    ¬ Tendsto (fun x : ℝ => 1 / x) (𝓝[≠] 0) atTop ∧
    ¬ Tendsto (fun x : ℝ => 1 / x) (𝓝[≠] 0) atBot := by
  have h : swings (fun x : ℝ => 1 / x) (𝓝[≠] 0) := fun M =>
    ⟨(example_2_15.1.eventually_gt_atTop M).frequently.filter_mono (nhdsGT_le_nhdsNE _),
      (example_2_15.2.eventually_lt_atBot M).frequently.filter_mono (nhdsLT_le_nhdsNE _)⟩
  exact ⟨h, h.noEscape.1, h.noEscape.2.1⟩

abbrev OpposingReciprocalTails := p019_l65

def weightedWave (x : ℝ) := (1 / x) * Real.sin (1 / x)

private lemma weighted_sample (θ : ℝ) (i : ℕ) :
    weightedWave (sample θ i) = phase θ i * Real.sin θ := by
  change (1 / sample θ i) * wave (sample θ i) = _
  rw [wave_sample]
  simp only [sample, one_div, inv_inv]

private lemma reflect_sample (θ : ℝ) :
    Tendsto (fun i => -sample θ i) atTop (𝓝[<] 0) := by
  have h := sample_tendsto θ
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [neg_zero] using (tendsto_nhdsWithin_iff.mp h).1.neg
  · exact (tendsto_nhdsWithin_iff.mp h).2.mono fun _ hx => mem_Iio.mpr (neg_lt_zero.mpr (mem_Ioi.mp hx))

private lemma weighted_reflect (x : ℝ) : weightedWave (-x) = weightedWave x := by
  simp [weightedWave, div_neg, Real.sin_neg]

theorem p019_l95 :
    swings weightedWave (𝓝[>] 0) ∧ swings weightedWave (𝓝[<] 0) ∧
    swings weightedWave (𝓝[≠] 0) := by
  have hp : Tendsto (weightedWave ∘ sample (π / 2)) atTop atTop := by
    refine (phase_tendsto (π / 2)).congr fun i => ?_
    rw [Function.comp_apply, weighted_sample, Real.sin_pi_div_two, mul_one]
  have hn : Tendsto (weightedWave ∘ sample (-(π / 2))) atTop atBot := by
    refine (tendsto_neg_atTop_atBot.comp (phase_tendsto (-(π / 2)))).congr fun i => ?_
    simp only [Function.comp_apply, weighted_sample, Real.sin_neg, Real.sin_pi_div_two, mul_neg,
      mul_one]
  have hr : swings weightedWave (𝓝[>] 0) := fun M =>
    ⟨(sample_tendsto (π / 2)).frequently (hp.eventually_gt_atTop M).frequently,
     (sample_tendsto (-(π / 2))).frequently (hn.eventually_lt_atBot M).frequently⟩
  refine ⟨hr, fun M => ?_, fun M =>
    ⟨(hr M).1.filter_mono (nhdsGT_le_nhdsNE _), (hr M).2.filter_mono (nhdsGT_le_nhdsNE _)⟩⟩
  constructor
  · apply (reflect_sample (π / 2)).frequently
    simp only [weighted_reflect]
    exact (hp.eventually_gt_atTop M).frequently
  · apply (reflect_sample (-(π / 2))).frequently
    simp only [weighted_reflect]
    exact (hn.eventually_lt_atBot M).frequently

abbrev UnboundedOscillationOnBothSides := p019_l95

theorem example_2_16 :
    ∀ F ∈ ({𝓝[>] (0 : ℝ), 𝓝[<] 0, 𝓝[≠] 0} : Set (Filter ℝ)),
      ¬ Tendsto weightedWave F atTop ∧ ¬ Tendsto weightedWave F atBot ∧
        ¬ ∃ L, Tendsto weightedWave F (𝓝 L) := by
  intro F hF
  simp only [mem_insert_iff, mem_singleton_iff] at hF
  rcases hF with rfl | rfl | rfl
  · exact p019_l95.1.noEscape
  · exact p019_l95.2.1.noEscape
  · exact p019_l95.2.2.noEscape

abbrev ThreeFailuresOfEscape := example_2_16

def reciprocalMinusCube (x : ℝ) := 1 / x - x ^ 3

theorem example_2_17 :
    Tendsto reciprocalMinusCube atTop atBot ∧ Tendsto reciprocalMinusCube atBot atTop := by
  have h : Tendsto reciprocalMinusCube atTop atBot := by
    refine strict_bot.mpr fun m => ?_
    have ht := tendsto_pow_atTop (α := ℝ) (n := 3) (by decide)
    filter_upwards [ht.eventually_gt_atTop (1 - m),
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).eventually (gt_mem_nhds zero_lt_one)] with x hx hi
    rw [reciprocalMinusCube, one_div]
    linarith
  refine ⟨h, (tendsto_neg_atBot_atTop.comp (h.comp tendsto_neg_atBot_atTop)).congr fun x => ?_⟩
  simp only [Function.comp_apply, reciprocalMinusCube, div_neg]
  ring

abbrev CubicDominance := example_2_17

theorem p020_l16 (A : Set ℝ) (f : ℝ → ℝ) :
    (¬ BddAbove A → (Tendsto f (upperTail A) atBot ↔
      ∀ m : ℝ, ∃ M : ℝ, ∀ x ∈ A, M < x → f x < m)) ∧
    (¬ BddBelow A → (Tendsto f (lowerTail A) atTop ↔
      ∀ M : ℝ, ∃ m : ℝ, ∀ x ∈ A, x < m → M < f x)) := by
  constructor <;> intro _ <;> simp only [strict_top, strict_bot, eventually_upper, eventually_lower]

abbrev OppositeTailThresholds := p020_l16

end Hunter.AnIntroductionToRealAnalysis.Chapter02
