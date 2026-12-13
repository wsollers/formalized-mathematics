import Bruckner.ElementaryRealAnalysis.Chapter08.FiniteDiscontinuities
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannClasses
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannExamples

/-! Exercises 8.6.3, 7 and 11. A reciprocal may be unbounded without
ever dividing by zero. Taking absolute values can hide all oscillation. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set MeasureTheory Chapter04 Chapter06
open scoped Topology

variable {a b : ℝ} {f : ℝ → ℝ}

theorem note_233 (hn : ∀ x ∈ Icc a b, f x ≠ 0) :
    (∃ M : ℝ, ∀ x ∈ Icc a b, |1 / f x| ≤ M) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc a b, c < |f x| := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨1 / (|M| + 1), by positivity, fun x hx => ?_⟩
    have h := hM x hx
    rw [abs_one_div] at h
    have hlt : 1 / |f x| < |M| + 1 :=
      h.trans_lt ((le_abs_self M).trans_lt (lt_add_one _))
    rw [div_lt_iff₀ (abs_pos.mpr (hn x hx))] at hlt
    exact (div_lt_iff₀ (by positivity : 0 < |M| + 1)).mpr (by linarith)
  · rintro ⟨c, hc, h⟩
    refine ⟨1 / c, fun x hx => ?_⟩
    rw [abs_one_div]
    exact one_div_le_one_div_of_le hc (h x hx).le

abbrev ReciprocalBoundIffSeparatedFromZero := @note_233

theorem exercise_8_6_3_iff (hf : RiemannIntegrable f a b) (hn : ∀ x ∈ Icc a b, f x ≠ 0) :
    RiemannIntegrable (fun x => 1 / f x) a b ↔ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc a b, c < |f x| := by
  obtain ⟨I, hI⟩ := hf
  rw [← note_233 hn, theorem_8_17 hI.1]
  refine ⟨And.left, fun hb => ⟨hb, (definition_6_30_iff _).mpr
    (measure_mono_null ?_ ((definition_6_30_iff _).mp (p541_l09 ⟨I, hI⟩)))⟩⟩
  rintro x ⟨hx, hd⟩
  exact ⟨hx, fun h => hd (continuousWithinAt_const.div h (hn x hx))⟩

abbrev RiemannReciprocalIffSeparatedFromZero := @exercise_8_6_3_iff

theorem exercise_8_6_3 :
    ∃ g : ℝ → ℝ, RiemannIntegrable g 0 1 ∧ (∀ x ∈ Icc (0 : ℝ) 1, g x ≠ 0) ∧
      ¬ RiemannIntegrable (fun x => 1 / g x) 0 1 := by
  let g (x : ℝ) := if x = 0 then (1 : ℝ) else x
  have hn (x : ℝ) (_ : x ∈ Icc (0 : ℝ) 1) : g x ≠ 0 := by
    by_cases h : x = 0 <;> simp [g, h]
  have hg : RiemannIntegrable g 0 1 := by
    refine exercise_8_2_15 zero_lt_one ⟨1, ?_⟩ ((finite_singleton 0).subset ?_)
    · intro x hx
      by_cases h : x = 0
      · simp [g, h]
      simpa only [g, if_neg h, abs_of_nonneg hx.1] using hx.2
    · rintro x ⟨hx, hd⟩
      by_contra h
      apply hd
      refine continuousWithinAt_id.congr_of_eventuallyEq_of_mem ?_ hx
      filter_upwards [eventually_ne_nhdsWithin (show x ≠ 0 from h)] with y hy
      exact if_neg hy
  refine ⟨g, hg, hn, fun h => ?_⟩
  obtain ⟨c, hc, hsep⟩ := (exercise_8_6_3_iff hg hn).mp h
  let x := min c 1
  have hx : 0 < x := lt_min hc zero_lt_one
  have hlt := hsep x ⟨hx.le, min_le_right _ _⟩
  rw [show g x = x from if_neg hx.ne', abs_of_pos hx] at hlt
  exact (min_le_left c 1).not_gt hlt

abbrev NonvanishingDoesNotGiveRiemannReciprocal := exercise_8_6_3

theorem exercise_8_6_11 :
    ∃ g : ℝ → ℝ, (∀ x, |g x| = 1) ∧ RiemannIntegrable (fun x => |g x|) 0 1 ∧
      ¬ RiemannIntegrable g 0 1 := by
  let χ := Chapter05.RealCharacteristic RationalPoints
  let g (x : ℝ) := 2 * χ x - 1
  have hg (x : ℝ) : |g x| = 1 := by
    unfold g χ
    by_cases h : x ∈ RationalPoints
    · rw [(Chapter05.p318_l33 x).1 h]; norm_num
    · rw [(Chapter05.p318_l33 x).2 h]; norm_num
  refine ⟨g, hg, ?_, fun hi => example_8_13.2 ?_⟩
  · rw [show (fun x => |g x|) = fun _ => (1 : ℝ) from funext hg]
    exact p533_l42 zero_lt_one continuousOn_const
  · refine (theorem_8_17 zero_lt_one).mpr ⟨⟨1, example_8_13.1⟩, ?_⟩
    refine (definition_6_30_iff _).mpr (measure_mono_null ?_
      ((definition_6_30_iff _).mp (p541_l09 hi)))
    rintro x ⟨hx, hd⟩
    refine ⟨hx, fun hc => hd ?_⟩
    have he : χ = fun y => (g y + 1) / 2 := by funext y; unfold g; ring
    change ContinuousWithinAt χ (Icc 0 1) x
    rw [he]
    exact (hc.add continuousWithinAt_const).div_const _

abbrev AbsoluteValueCanHideFailureOfRiemannIntegrability := exercise_8_6_11

theorem exercise_8_6_7 :
    ∃ (g : ℝ → ℝ) (x : ℝ), x ∈ Icc (0 : ℝ) 1 ∧ ¬ ContinuousWithinAt g (Icc 0 1) x ∧
      ContinuousWithinAt (fun y => |g y|) (Icc 0 1) x := by
  obtain ⟨g, hg, _, hn⟩ := exercise_8_6_11
  have h : ¬ ContinuousOn g (Icc 0 1) := fun hc => hn (p533_l42 zero_lt_one hc)
  unfold ContinuousOn at h
  push Not at h
  obtain ⟨x, hx, hd⟩ := h
  refine ⟨g, x, hx, hd, ?_⟩
  rw [show (fun y => |g y|) = fun _ => (1 : ℝ) from funext hg]
  exact continuousWithinAt_const

abbrev AbsoluteValueCanRemoveADiscontinuity := exercise_8_6_7

end Bruckner.ElementaryRealAnalysis.Chapter08
