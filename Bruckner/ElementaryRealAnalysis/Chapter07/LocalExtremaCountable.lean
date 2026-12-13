import Bruckner.ElementaryRealAnalysis.Chapter07.LocalExtrema
import Mathlib.Algebra.Order.Floor.Ring

/-! §7.5, Exercises 6–7 and Notes 181–182. At fixed radius a sufficiently
short interval contains at most one strict peak, or one weak peak *value*. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter
open scoped Topology
noncomputable section

def p448_l14 (f : ℝ → ℝ) (x : ℝ) : Prop := ∀ᶠ y in 𝓝[≠] x, f y < f x
abbrev StrictLocalMaximum := p448_l14

theorem strictLocalMaximum_isLocalMax {f : ℝ → ℝ} {x : ℝ} (h : StrictLocalMaximum f x) :
    IsLocalMax f x := by
  filter_upwards [eventually_nhdsWithin_iff.mp h] with y hy
  rcases eq_or_ne y x with rfl | hn
  · exact le_rfl
  · exact (hy hn).le

abbrev StrictPeakIsLocalMaximum := @strictLocalMaximum_isLocalMax

def strictPeakLayer (f : ℝ → ℝ) (n : ℕ) : Set ℝ :=
  {x | ∀ t, 0 < |x - t| → |x - t| < 1 / ((n : ℝ) + 1) → f t < f x}

abbrev StrictPeakLayer := strictPeakLayer

theorem note_181 (f : ℝ → ℝ) :
    {x | StrictLocalMaximum f x} = ⋃ n, StrictPeakLayer f n := by
  ext x
  rw [mem_iUnion]
  constructor
  · intro h
    obtain ⟨r, hr, hs⟩ := Metric.mem_nhdsWithin_iff.mp
      (show {t | f t < f x} ∈ 𝓝[≠] x from h)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    refine ⟨n, fun t hp hd => hs ⟨?_, ?_⟩⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
      exact hd.trans hn
    · exact (sub_ne_zero.mp (abs_pos.mp hp)).symm
  · rintro ⟨n, hn⟩
    change {t | f t < f x} ∈ 𝓝[≠] x
    apply Metric.mem_nhdsWithin_iff.mpr
    refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
    rintro t ⟨ht, hne⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at ht
    exact hn t (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (show t ≠ x from hne)))) ht

abbrev StrictPeaksAsUnionOfReciprocalRadiusLayers := note_181

private theorem countableLayerImage (A : Set ℝ) (g : ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    (he : ∀ x ∈ A, ∀ y ∈ A, |x - y| < r → g x = g y) : (g '' A).Countable := by
  let B (q : ℚ) := g '' (A ∩ Ioo (q : ℝ) (q + r))
  have hb (q : ℚ) : (B q).Subsingleton := by
    rintro _ ⟨x, ⟨hx, hl, hu⟩, rfl⟩ _ ⟨y, ⟨hy, hm, hv⟩, rfl⟩
    exact he x hx y hy (abs_lt.mpr ⟨by linarith, by linarith⟩)
  apply (countable_iUnion fun q => (hb q).countable).mono
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show x - r < x by linarith)
  exact mem_iUnion.mpr ⟨q, x, ⟨hx, hq', by linarith⟩, rfl⟩

theorem exercise_7_5_6 (f : ℝ → ℝ) : {x | StrictLocalMaximum f x}.Countable := by
  rw [note_181]
  apply countable_iUnion
  intro n
  have hh : (id '' StrictPeakLayer f n).Countable := by
    apply countableLayerImage _ _ (by positivity : 0 < 1 / ((n : ℝ) + 1))
    intro x hx y hy h
    by_contra hn
    have hne : x ≠ y := hn
    have h₁ := hx y (abs_pos.mpr (sub_ne_zero.mpr hne)) h
    have h₂ := hy x (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) (by rwa [abs_sub_comm])
    exact h₁.asymm h₂
  simpa using hh

abbrev StrictLocalMaximaAreCountable := exercise_7_5_6

theorem exercise_7_5_7_a :
    ∃ f : ℝ → ℝ, (∀ x, IsLocalMax f x) ∧ (range f).Infinite := by
  refine ⟨fun x => (⌊x⌋ : ℝ), ?_, ?_⟩
  · intro x
    filter_upwards [Iio_mem_nhds (Int.lt_floor_add_one x)] with y hy
    exact Int.cast_le.mpr (Int.floor_le_iff.mpr hy)
  · have hi : Function.Injective (fun z : ℤ => (z : ℝ)) := fun _ _ h => Int.cast_injective h
    apply (infinite_range_of_injective hi).mono
    rintro _ ⟨z, rfl⟩
    exact ⟨z, by simp⟩

abbrev FloorHasInfiniteRangeAndPeaksEverywhere := exercise_7_5_7_a

def weakPeakLayer (f : ℝ → ℝ) (n : ℕ) : Set ℝ :=
  {x | ∀ t, |x - t| < 1 / ((n : ℝ) + 1) → f t ≤ f x}

abbrev WeakPeakLayer := weakPeakLayer

theorem note_182 (f : ℝ → ℝ) :
    {x | IsLocalMax f x} = (⋃ n, WeakPeakLayer f n) ∧
    ∀ n, (f '' WeakPeakLayer f n).Countable := by
  constructor
  · ext x
    rw [mem_iUnion]
    constructor
    · intro h
      obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (show {t | f t ≤ f x} ∈ 𝓝 x from h)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      refine ⟨n, fun t ht => hs ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
      exact ht.trans hn
    · rintro ⟨n, hn⟩
      filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < 1 / ((n : ℝ) + 1))] with t ht
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at ht
      exact hn t ht
  · intro n
    apply countableLayerImage _ _ (by positivity : 0 < 1 / ((n : ℝ) + 1))
    intro x hx y hy h
    exact le_antisymm (hy x (by rwa [abs_sub_comm])) (hx y h)

abbrev WeakPeaksHaveCountablyManyValuesPerLayer := note_182

theorem exercise_7_5_7_b {f : ℝ → ℝ} (h : ∀ x, IsLocalMax f x) : (range f).Countable := by
  obtain ⟨he, hc⟩ := note_182 f
  apply (countable_iUnion hc).mono
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ {t | IsLocalMax f t} := h x
  rw [he, mem_iUnion] at hx
  obtain ⟨n, hn⟩ := hx
  exact mem_iUnion.mpr ⟨n, x, hn, rfl⟩

abbrev PeaksEverywhereForceCountableRange := @exercise_7_5_7_b

end
end Bruckner.ElementaryRealAnalysis.Chapter07
