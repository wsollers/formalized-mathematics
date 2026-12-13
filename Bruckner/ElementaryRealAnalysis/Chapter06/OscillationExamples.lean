import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionIndicators
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitExtremesExamples
import Bruckner.ElementaryRealAnalysis.Chapter05.MonotoneLimits
import Bruckner.ElementaryRealAnalysis.Chapter05.OscillatingIVP
import Bruckner.ElementaryRealAnalysis.Chapter06.Oscillation
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! §6.7.1, Exercises 6.7.3–4 and Note 159. Only the radius approaches
zero from the right; the intervals themselves retain their center. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Filter Set
open scoped ENNReal Topology
open Chapter04 (RationalPoints)
open Chapter05 (RealCharacteristic ReciprocalSine AmplifiedReciprocalSine)

abbrev note_159 := @Chapter05.theorem_5_60
abbrev MonotoneSideLimitsForOscillation := @note_159

-- Use the complete-order version of the hint, since every diameter may be infinite.
theorem exercise_6_7_3 (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    Tendsto (fun δ : ℝ => OscillationOn f (I ∩ Ioo (x - δ) (x + δ)))
      (𝓝[>] 0) (𝓝 (OscillationWithin f I x)) := by
  have hm : Monotone (fun δ : ℝ => OscillationOn f (I ∩ Ioo (x - δ) (x + δ))) := by
    intro r s hrs
    apply Metric.ediam_mono
    apply image_mono
    exact fun _ hy => ⟨hy.1, Ioo_subset_Ioo (sub_le_sub_left hrs x)
      (add_le_add_right hrs x) hy.2⟩
  have h := hm.tendsto_nhdsGT 0
  rw [sInf_image] at h
  exact h

abbrev OscillationAsRightLimitOfDiameters := exercise_6_7_3

private theorem centeredLimit (f : ℝ → ℝ) :
    Tendsto (fun δ : ℝ => Metric.ediam (f '' Ioo (-δ) δ))
      (𝓝[>] 0) (𝓝 (OscillationWithin f univ 0)) := by
  simpa only [univ_inter, zero_sub, zero_add] using exercise_6_7_3 f univ 0

private theorem differenceLeDiameter {S : Set ℝ} {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    ENNReal.ofReal (b - a) ≤ Metric.ediam S := by
  refine le_trans ?_ (Metric.edist_le_ediam_of_mem hb ha)
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

theorem exercise_6_7_4_a :
    OscillationWithin (fun x : ℝ => if x = 0 then 4 else x) univ 0 = 4 := by
  let f : ℝ → ℝ := fun x => if x = 0 then 4 else x
  refine le_antisymm ?_ ?_
  · have hi : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hu : Tendsto (fun δ : ℝ => ENNReal.ofReal (4 + δ)) (𝓝[>] 0) (𝓝 4) := by
      simpa only [add_zero, ENNReal.ofReal_ofNat] using ENNReal.tendsto_ofReal (hi.const_add 4)
    apply le_of_tendsto_of_tendsto (centeredLimit f) hu
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 4 by norm_num)] with δ hδ
    have hsub : f '' Ioo (-δ) δ ⊆ Icc (-δ) 4 := by
      rintro _ ⟨x, hx, rfl⟩
      by_cases h : x = 0
      · simp only [f, if_pos h]
        exact ⟨by linarith [hδ.1], le_rfl⟩
      · simp only [f, if_neg h]
        exact ⟨hx.1.le, (hx.2.trans hδ.2).le⟩
    simpa only [Real.ediam_Icc, sub_neg_eq_add] using Metric.ediam_mono hsub
  · apply ge_of_tendsto (centeredLimit f)
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hpos : 0 < δ := hδ
    obtain ⟨x, hx, hx'⟩ := exists_between (neg_neg_of_pos hpos)
    have hxmem : x ∈ f '' Ioo (-δ) δ :=
      ⟨x, ⟨hx, hx'.trans hpos⟩, if_neg hx'.ne⟩
    have hfour : 4 ∈ f '' Ioo (-δ) δ :=
      ⟨0, ⟨neg_neg_of_pos hpos, hpos⟩, if_pos rfl⟩
    refine le_trans ?_ (differenceLeDiameter hxmem hfour)
    exact ENNReal.ofNat_le_ofReal.mpr (by linarith)

abbrev IdentityWithCentralFourOscillation := exercise_6_7_4_a

private theorem oscillationOfRecurringExtrema (f : ℝ → ℝ) (a b : ℝ)
    (hbounds : ∀ x, f x ∈ Icc a b)
    (hlevels : ∀ δ : ℝ, 0 < δ → a ∈ f '' Ioo (-δ) δ ∧ b ∈ f '' Ioo (-δ) δ) :
    OscillationWithin f univ 0 = ENNReal.ofReal (b - a) := by
  refine tendsto_nhds_unique_of_eventuallyEq (centeredLimit f) tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨ha, hb⟩ := hlevels δ hδ
  refine le_antisymm ?_ (differenceLeDiameter ha hb)
  rw [← Real.ediam_Icc]
  apply Metric.ediam_mono
  rintro _ ⟨x, _, rfl⟩
  exact hbounds x

theorem exercise_6_7_4_b :
    OscillationWithin (RealCharacteristic (RationalPointsᶜ)) univ 0 = 1 := by
  refine (oscillationOfRecurringExtrema (RealCharacteristic (RationalPointsᶜ)) 0 1 ?_ ?_).trans ?_
  · intro x
    by_cases hx : x ∈ RationalPointsᶜ
    · rw [show RealCharacteristic (RationalPointsᶜ) x = 1 from indicator_of_mem hx _]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [show RealCharacteristic (RationalPointsᶜ) x = 0 from indicator_of_notMem hx _]
      exact ⟨le_rfl, zero_le_one⟩
  · intro δ hδ
    obtain ⟨⟨x, hx, hq⟩, ⟨y, hy, hi⟩⟩ :=
      Chapter04.example_4_2_5.2 (-δ) δ ((neg_neg_of_pos hδ).trans hδ)
    exact ⟨⟨x, hx, indicator_of_notMem (show x ∉ RationalPointsᶜ from fun h => h hq) _⟩,
      ⟨y, hy, indicator_of_mem hi _⟩⟩
  · rw [sub_zero, ENNReal.ofReal_one]

abbrev IrrationalCharacteristicOscillation := exercise_6_7_4_b

private theorem oscillationOfReciprocalPeaks {f : ℝ → ℝ}
    (h : ∀ M : ℝ, 0 < M → ∃ t : ℝ, M < t ∧ f (1 / t) = t) :
    OscillationWithin f univ 0 = ⊤ := by
  refine tendsto_nhds_unique_of_eventuallyEq (centeredLimit f) tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hpos : 0 < δ := hδ
  apply Metric.ediam_eq_top_iff_unbounded.mpr
  intro hb
  obtain ⟨M, hM⟩ := hb.bddAbove
  obtain ⟨t, ht, hft⟩ := h (max (1 / δ) M) ((one_div_pos.mpr hpos).trans_le (le_max_left _ _))
  have hlt := (le_max_left _ _).trans_lt ht
  have ht' := (one_div_pos.mpr hpos).trans hlt
  have hx : 1 / t ∈ Ioo (-δ) δ :=
    ⟨(neg_neg_of_pos hpos).trans (one_div_pos.mpr ht'), (one_div_lt ht' hpos).mpr hlt⟩
  exact ((le_max_right _ _).trans_lt ht).not_ge (hM ⟨1 / t, hx, hft⟩)

theorem exercise_6_7_4_c :
    OscillationWithin ({x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / (n : ℝ)}.indicator
      (fun x => 1 / x)) univ 0 = ⊤ := by
  apply oscillationOfReciprocalPeaks
  intro M hM
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hn' : 0 < n := by exact_mod_cast hM.trans hn
  refine ⟨n, hn, ?_⟩
  have hx : 1 / (n : ℝ) ∈ {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = 1 / (k : ℝ)} :=
    ⟨n, hn', rfl⟩
  rw [indicator_of_mem hx, one_div_one_div]

abbrev ReciprocalIntegerSpikesHaveInfiniteOscillation := exercise_6_7_4_c

private theorem sineLevelNearZero {δ d : ℝ} (hδ : 0 < δ) (hd : d ∈ Icc (-1 : ℝ) 1) :
    d ∈ ReciprocalSine '' Ioo (-δ) δ := by
  obtain ⟨x, hx, hxd⟩ := (Chapter05.p328_l22 (Ioo (-δ) δ)
    (Ioo_mem_nhds (neg_neg_of_pos hδ) hδ) d hd).nonempty
  exact ⟨x, hx, hxd⟩

theorem exercise_6_7_4_d :
    OscillationWithin ReciprocalSine univ 0 = 2 := by
  refine (oscillationOfRecurringExtrema ReciprocalSine (-1) 1
    (fun x => Real.sin_mem_Icc (1 / x)) ?_).trans ?_
  · intro δ hδ
    exact ⟨sineLevelNearZero hδ (by norm_num), sineLevelNearZero hδ (by norm_num)⟩
  · rw [show (1 : ℝ) - -1 = 2 by norm_num, ENNReal.ofReal_ofNat]

abbrev ReciprocalSineOscillation := exercise_6_7_4_d

theorem exercise_6_7_4_e :
    OscillationWithin (fun x : ℝ => if x = 0 then 7 else ReciprocalSine x) univ 0 = 8 := by
  let f : ℝ → ℝ := fun x => if x = 0 then 7 else ReciprocalSine x
  refine (oscillationOfRecurringExtrema f (-1) 7 ?_ ?_).trans ?_
  · intro x
    by_cases hx : x = 0
    · norm_num [f, hx]
    · rw [show f x = ReciprocalSine x from if_neg hx]
      have hs := Real.sin_mem_Icc (1 / x)
      exact ⟨hs.1, hs.2.trans (by norm_num)⟩
  · intro δ hδ
    obtain ⟨x, hx, hfx⟩ := sineLevelNearZero (d := -1) hδ (by norm_num)
    have hx' : x ≠ 0 := by
      intro he
      rw [he, Chapter05.example_5_28.1] at hfx
      norm_num at hfx
    exact ⟨⟨x, hx, by simp only [f, if_neg hx', hfx]⟩,
      ⟨0, ⟨neg_neg_of_pos hδ, hδ⟩, if_pos rfl⟩⟩
  · rw [show (7 : ℝ) - -1 = 8 by norm_num, ENNReal.ofReal_ofNat]

abbrev ReciprocalSineWithCentralSevenOscillation := exercise_6_7_4_e

open Chapter05.LimitExtremes (peak peak_atTop peak_sine)

theorem exercise_6_7_4_f :
    OscillationWithin AmplifiedReciprocalSine univ 0 = ⊤ := by
  apply oscillationOfReciprocalPeaks
  intro M _
  obtain ⟨n, hn⟩ := (peak_atTop.eventually (eventually_gt_atTop M)).exists
  refine ⟨peak n, hn, ?_⟩
  change 1 / (1 / peak n) * Real.sin (1 / (1 / peak n)) = peak n
  rw [one_div_one_div, peak_sine, mul_one]

abbrev AmplifiedReciprocalSineHasInfiniteOscillation := exercise_6_7_4_f

end Bruckner.ElementaryRealAnalysis.Chapter06
