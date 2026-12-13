import Bruckner.ElementaryRealAnalysis.Chapter09.FunctionLimits
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionIndicators
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exercise 9.2.7 and Note 242. A bound for each term separately is
different from one fixed bound. “Linear” means a straight line, including
a possible intercept. Discontinuity at an endpoint is relative to the interval. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter
open Chapter04 (RationalPoints)
open Chapter05 (RealCharacteristic)
open scoped Topology

variable {a b : ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}

private theorem pointwiseScaleToZero (g : ℝ → ℝ) :
    PointwiseLimitOn (fun n x => g x / ((n : ℝ) + 1)) (fun _ => 0) (Icc 0 1) := by
  intro x _
  simpa only [Nat.cast_add, Nat.cast_one] using
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_div_atTop_nhds_zero_nat (g x))

theorem exercise_9_2_7_a :
    ∃ (G : ℕ → ℝ → ℝ) (g : ℝ → ℝ), PointwiseLimitOn G g (Icc 0 1) ∧
      (∀ n, StrictMonoOn (G n) (Icc 0 1)) ∧ ¬ StrictMonoOn g (Icc 0 1) := by
  refine ⟨_, _, pointwiseScaleToZero id, ?_, ?_⟩
  · intro n x _ y _ h
    exact div_lt_div_of_pos_right h (by positivity)
  intro h
  exact lt_irrefl _ (h (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one)

abbrev StrictIncreaseCanFlattenInTheLimit := exercise_9_2_7_a

theorem exercise_9_2_7_b (h : PointwiseLimitOn F f (Icc a b))
    (hm : ∀ n, MonotoneOn (F n) (Icc a b)) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_frequently_monotoneOn_of_tendsto (Eventually.of_forall hm).frequently h

abbrev PointwiseLimitsPreserveNondecrease := @exercise_9_2_7_b

theorem exercise_9_2_7_c :
    ∃ (G : ℕ → ℝ → ℝ) (g : ℝ → ℝ), PointwiseLimitOn G g (Icc 0 1) ∧
      (∀ n, ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |G n x| ≤ M) ∧
      ¬ ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M := by
  -- The reciprocal is assigned its Lean value 0 at the left endpoint.
  refine ⟨fun n x => min |x⁻¹| (n : ℝ), fun x => |x⁻¹|, ?_, ?_, ?_⟩
  · intro x _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop |x⁻¹|)] with n hn
    exact (min_eq_left hn).symm
  · intro n
    refine ⟨n, fun x _ => ?_⟩
    rw [abs_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg n))]
    exact min_le_right _ _
  rintro ⟨M, hM⟩
  let y := max M 1 + 1
  have hy : 1 < y := by dsimp [y]; linarith [le_max_right M 1]
  have hm : M < y := by dsimp [y]; linarith [le_max_left M 1]
  have hp := zero_lt_one.trans hy
  have h := hM y⁻¹ ⟨(inv_pos.mpr hp).le, (inv_lt_one_of_one_lt₀ hy).le⟩
  dsimp only at h
  rw [inv_inv, abs_abs, abs_of_pos hp] at h
  exact hm.not_ge h

abbrev TermwiseBoundsNeedNotBoundTheLimit := exercise_9_2_7_c

theorem exercise_9_2_7_d :
    ∃ (G : ℕ → ℝ → ℝ) (g : ℝ → ℝ), PointwiseLimitOn G g (Icc 0 1) ∧
      (∀ n, ∀ x ∈ Icc (0 : ℝ) 1, ¬ ContinuousWithinAt (G n) (Icc 0 1) x) ∧
      ContinuousOn g (Icc 0 1) := by
  refine ⟨_, _, pointwiseScaleToZero (RealCharacteristic RationalPoints),
    ?_, continuousOn_const⟩
  intro n x hx hc
  have he : ContinuousWithinAt (RealCharacteristic RationalPoints) (Icc 0 1) x := by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simpa only [div_mul_cancel₀ _ hn] using hc.mul_const ((n : ℝ) + 1)
  rcases hx.2.eq_or_lt with hx₁ | hx₁
  · subst x
    exact (Chapter05.p319_l06 1).2
      ⟨_, he.tendsto.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))⟩
  exact (Chapter05.p319_l06 x).1 ⟨_, he.tendsto.mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ⟨hx.1, hx₁⟩))⟩

abbrev EverywhereDiscontinuousFunctionsCanTendToZero := exercise_9_2_7_d

theorem exercise_9_2_7_e (h : PointwiseLimitOn F f (Icc a b))
    (hc : ∀ n, ∃ c : ℝ, ∀ x ∈ Icc a b, F n x = c) :
    ∃ c : ℝ, ∀ x ∈ Icc a b, f x = c := by
  refine ⟨f a, fun x hx => ?_⟩
  have ha := left_mem_Icc.mpr (hx.1.trans hx.2)
  refine tendsto_nhds_unique (h x hx) ((h a ha).congr fun n => ?_)
  obtain ⟨_, hn⟩ := hc n
  exact (hn a ha).trans (hn x hx).symm

abbrev PointwiseLimitsPreserveConstancy := @exercise_9_2_7_e

theorem exercise_9_2_7_f :
    ∃ (G : ℕ → ℝ → ℝ) (g : ℝ → ℝ), PointwiseLimitOn G g (Icc 0 1) ∧
      (∀ n, ∀ x ∈ Icc (0 : ℝ) 1, 0 < G n x) ∧
      ¬ ∀ x ∈ Icc (0 : ℝ) 1, 0 < g x := by
  refine ⟨_, _, pointwiseScaleToZero (fun _ => 1), ?_, ?_⟩
  · intro n _ _
    exact div_pos zero_lt_one (by positivity)
  intro h
  exact lt_irrefl _ (h 0 (left_mem_Icc.mpr zero_le_one))

abbrev PositiveTermsCanHaveZeroLimit := exercise_9_2_7_f

theorem exercise_9_2_7_g (h : PointwiseLimitOn F f (Icc a b))
    (hl : ∀ n, ∃ m c : ℝ, ∀ x ∈ Icc a b, F n x = m * x + c) :
    ∃ m c : ℝ, ∀ x ∈ Icc a b, f x = m * x + c := by
  rcases lt_or_ge a b with hab | hab
  · have ha := left_mem_Icc.mpr hab.le
    have hb := right_mem_Icc.mpr hab.le
    let m := (f b - f a) / (b - a)
    refine ⟨m, f a - m * a, fun x hx => ?_⟩
    have hs := ((h b hb).sub (h a ha)).div_const (b - a)
    have ht := (hs.mul_const x).add ((h a ha).sub (hs.mul_const a))
    refine tendsto_nhds_unique (h x hx) (ht.congr fun n => ?_)
    obtain ⟨u, v, hn⟩ := hl n
    rw [hn b hb, hn a ha, hn x hx, show (u * b + v - (u * a + v)) / (b - a) = u by
      apply (div_eq_iff (sub_ne_zero.mpr hab.ne')).mpr
      ring]
    ring
  refine ⟨0, f a, fun x hx => ?_⟩
  rw [le_antisymm (hx.2.trans hab) hx.1, zero_mul, zero_add]

abbrev PointwiseLimitsPreserveStraightLines := @exercise_9_2_7_g

theorem exercise_9_2_7_h (h : PointwiseLimitOn F f (Icc a b))
    (hc : ∀ n, ConvexOn ℝ (Icc a b) (F n)) : ConvexOn ℝ (Icc a b) f := by
  refine ⟨convex_Icc a b, ?_⟩
  intro x hx y hy u v hu hv huv
  have hz := (hc 0).1 hx hy hu hv huv
  exact le_of_tendsto_of_tendsto' (h _ hz)
    (((h x hx).const_mul u).add ((h y hy).const_mul v))
    (fun n => (hc n).2 hx hy hu hv huv)

abbrev PointwiseLimitsPreserveConvexity := @exercise_9_2_7_h

/-- Note 242: the weak inequality does pass to the limit if the bound
is fixed before taking limits, in contrast to the quantifiers in (c). -/
theorem note_242 (h : PointwiseLimitOn F f (Icc a b)) {M : ℝ}
    (hb : ∀ n, ∀ x ∈ Icc a b, |F n x| ≤ M) :
    ∀ x ∈ Icc a b, |f x| ≤ M :=
  fun x hx => le_of_tendsto' (h x hx).abs fun n => hb n x hx

abbrev ACommonBoundSurvivesPointwiseLimits := @note_242

end Bruckner.ElementaryRealAnalysis.Chapter09
