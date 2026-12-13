import Bruckner.ElementaryRealAnalysis.Chapter10.Centered
import Bruckner.ElementaryRealAnalysis.Chapter02.UpperLowerRoots

/-! §10.2, Exercises 1–2 and Note 250. The quotient in the book is a real
quotient, so its denominator must be nonzero from some index onward. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Finset FormalMultilinearSeries
open Chapter02 (seqLower seqUpper)
open Chapter03 (OrderedSum PowerConverges PowerSeriesTerms)
open scoped Topology NNReal ENNReal

private theorem shiftedExtremes {u v : ℕ → ℝ} (h : ∀ᶠ n in atTop, u n = v (n + 1)) :
    seqLower u = seqLower v ∧ seqUpper u = seqUpper v := by
  have he : ∀ᶠ n in atTop, (u n : EReal) = (v (n + 1) : EReal) :=
    h.mono fun _ hn => congrArg Real.toEReal hn
  exact ⟨(liminf_congr he).trans (liminf_nat_add (fun n => (v n : EReal)) 1),
    (limsup_congr he).trans (limsup_nat_add (fun n => (v n : EReal)) 1)⟩

/-- Shift to Chapter 2's first index and repair only the finitely many zero
coefficients before applying the positive-sequence inequalities. -/
theorem note_250 (a : ℕ → ℝ) (ha : ∀ᶠ n in atTop, a n ≠ 0) :
    seqLower (fun n => |a (n + 1) / a n|) ≤ seqLower (fun n => |a n| ^ (1 / (n : ℝ))) ∧
    seqLower (fun n => |a n| ^ (1 / (n : ℝ))) ≤ seqUpper (fun n => |a n| ^ (1 / (n : ℝ))) ∧
    seqUpper (fun n => |a n| ^ (1 / (n : ℝ))) ≤ seqUpper (fun n => |a (n + 1) / a n|) := by
  let b : ℕ → ℝ := fun n => if a (n + 1) = 0 then 1 else |a (n + 1)|
  have hpos (n : ℕ) : 0 < b n := by
    by_cases h : a (n + 1) = 0
    · simp [b, h]
    · simpa only [b, if_neg h] using abs_pos.mpr h
  have hb : ∀ᶠ n in atTop, b n = |a (n + 1)| := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually ha] with n hn
    exact if_neg hn
  have hr := shiftedExtremes (u := Chapter02.termRatios b)
    (v := fun n => |a (n + 1) / a n|) (by
      filter_upwards [hb, (tendsto_add_atTop_nat 1).eventually hb] with n hn hs
      change b (n + 1) / b n = |a (n + 1 + 1) / a (n + 1)|
      rw [hs, hn, abs_div])
  have ht := shiftedExtremes (u := Chapter02.termRoots b)
    (v := fun n => |a n| ^ (1 / (n : ℝ))) (by
      filter_upwards [hb] with n hn
      simp only [Chapter02.termRoots, hn, one_div])
  have h := Chapter02.exercise_2_13_16 b hpos
  rwa [hr.1, hr.2, ht.1, ht.2] at h

abbrev SuccessiveMagnitudeRatiosEncloseCoefficientRoots := note_250

private theorem radiusOfReverseRatio (a : ℕ → ℝ) (ha : ∀ᶠ n in atTop, a n ≠ 0)
    {L : ℝ≥0∞} (h : Tendsto (fun n => ENNReal.ofReal |a n / a (n + 1)|) atTop (𝓝 L)) :
    SeriesRadius a = L := by
  have h' : Tendsto (fun n => ENNReal.ofReal |a (n + 1)| / ENNReal.ofReal |a n|)
      atTop (𝓝 L⁻¹) := by
    refine (tendsto_inv_iff.mpr h).congr' ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually ha] with n hn
    have hp : 0 < |a (n + 1)| := abs_pos.mpr hn
    rw [abs_div, ENNReal.ofReal_div_of_pos hp, ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
      (Or.inl (ENNReal.ofReal_pos.mpr hp).ne')]
  exact (Chapter03.exercise_3_6_25_e a h').trans (inv_inv L)

theorem exercise_10_2_2 (a : ℕ → ℝ) (ha : ∀ᶠ n in atTop, a n ≠ 0) :
    (∀ R : ℝ, Tendsto (fun n => |a n / a (n + 1)|) atTop (𝓝 R) →
      SeriesRadius a = ENNReal.ofReal R) ∧
    (Tendsto (fun n => |a n / a (n + 1)|) atTop atTop → SeriesRadius a = ⊤) := by
  exact ⟨fun _ h => radiusOfReverseRatio a ha (ENNReal.tendsto_ofReal h),
    fun h => radiusOfReverseRatio a ha (ENNReal.tendsto_ofReal_nhds_top.mpr h)⟩

abbrev RadiusFromFiniteOrInfiniteReverseRatioLimit := exercise_10_2_2

namespace RadiusExercises

/-- The actual coefficients in powers of `x`, not the coefficients in powers of `x²`. -/
abbrev evenSlots (u : ℕ → ℝ) (k : ℕ) : ℝ := if k % 2 = 0 then u (k / 2) else 0

theorem evenTerms (u : ℕ → ℝ) (x : ℝ) :
    PowerSeriesTerms (evenSlots u) x = evenSlots (fun k => u k * x ^ (2 * k)) := by
  funext k
  by_cases h : k % 2 = 0
  · simp only [PowerSeriesTerms, Chapter03.p193_l22, evenSlots, if_pos h,
      show 2 * (k / 2) = k by omega]
  · simp [PowerSeriesTerms, Chapter03.p193_l22, evenSlots, h]

private theorem evenPrefix (u : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, evenSlots u k = ∑ k ∈ range ((n + 1) / 2), u k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : n % 2 = 0
    · rw [show (n.succ + 1) / 2 = (n + 1) / 2 + 1 by omega, sum_range_succ,
        show (n + 1) / 2 = n / 2 by omega, evenSlots, if_pos h]
    · rw [show (n.succ + 1) / 2 = (n + 1) / 2 by omega, evenSlots, if_neg h, add_zero]

theorem evenSum (u : ℕ → ℝ) (s : ℝ) : OrderedSum (evenSlots u) s ↔ OrderedSum u s := by
  unfold OrderedSum Chapter03.definition_3_6
  constructor
  · intro h
    have ht : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop b] with n hn using by omega
    simpa only [Function.comp_def, evenPrefix, show ∀ n : ℕ, (2 * n + 1) / 2 = n by
      intro n; omega] using h.comp ht
  · intro h
    have ht : Tendsto (fun n : ℕ => (n + 1) / 2) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop (2 * b)] with n hn using by omega
    simpa only [Function.comp_def, evenPrefix] using h.comp ht

end RadiusExercises

open RadiusExercises

theorem exercise_10_2_1_a :
    SeriesRadius (evenSlots (fun k => (-1 : ℝ) ^ k)) = 1 ∧
    ∀ x s : ℝ, OrderedSum (PowerSeriesTerms (evenSlots (fun k => (-1 : ℝ) ^ k)) x) s ↔
      OrderedSum (fun k => (-1 : ℝ) ^ k * x ^ (2 * k)) s := by
  let a := evenSlots (fun k => (-1 : ℝ) ^ k)
  have he (x s : ℝ) : OrderedSum (PowerSeriesTerms a x) s ↔
      OrderedSum (fun k => (-1 : ℝ) ^ k * x ^ (2 * k)) s := by
    unfold a
    rw [evenTerms, evenSum]
  refine ⟨le_antisymm ?_ ?_, he⟩
  · by_contra! h
    have hc : PowerConverges a 1 := Chapter03.PowerAbsolutely.converges
      (Chapter03.powerAbsoluteInside (by simpa only [abs_one, ENNReal.ofReal_one] using h))
    obtain ⟨s, hs⟩ := hc
    have hz : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
      simpa only [one_pow, mul_one, abs_neg_one_pow, abs_zero] using
        (Chapter03.p149_l27 ((he 1 s).mp hs)).abs
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hz)
  · change ((1 : ℝ≥0) : ℝ≥0∞) ≤ (ofScalars ℝ a).radius
    apply (ofScalars ℝ a).le_radius_of_bound 1
    intro n
    rw [ofScalars_norm, Real.norm_eq_abs, NNReal.coe_one, one_pow, mul_one]
    by_cases h : n % 2 = 0 <;> simp [a, evenSlots, h, abs_neg_one_pow]

abbrev AlternatingEvenPowersHaveUnitRadius := exercise_10_2_1_a

theorem exercise_10_2_1_b :
    SeriesRadius (fun k => 1 / (k.factorial : ℝ)) = ⊤ :=
  Chapter03.exercise_3_6_25_d.2.1

abbrev ReciprocalFactorialSeriesIsEntire := exercise_10_2_1_b

theorem exercise_10_2_1_c : SeriesRadius (fun k => (k : ℝ)) = 1 := by
  have hn : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≠ 0 :=
    (eventually_gt_atTop (0 : ℕ)).mono fun n h => (Nat.cast_pos.mpr h : (0 : ℝ) < n).ne'
  have ht : Tendsto (fun n : ℕ => |(n : ℝ) / ((n + 1 : ℕ) : ℝ)|) atTop (𝓝 1) := by
    simpa only [Nat.cast_succ, abs_one] using (tendsto_natCast_div_add_atTop (1 : ℝ)).abs
  exact ((exercise_10_2_2 (fun n => (n : ℝ)) hn).1 1 ht).trans ENNReal.ofReal_one

abbrev LinearCoefficientsHaveUnitRadius := exercise_10_2_1_c

theorem exercise_10_2_1_d : SeriesRadius (fun k => (k.factorial : ℝ)) = 0 :=
  Chapter03.exercise_3_6_25_d.1

abbrev FactorialSeriesHasZeroRadius := exercise_10_2_1_d

end Bruckner.ElementaryRealAnalysis.Chapter10
