import Bruckner.ElementaryRealAnalysis.Chapter10.RadiusExercises
import Bruckner.ElementaryRealAnalysis.Chapter03.Criteria
import Bruckner.ElementaryRealAnalysis.Chapter03.PowerTestsEndpoints

/-! §10.2, Exercises 5–8. Positive oscillating coefficients separate the
two radius tests. Zero insertion preserves ordered endpoint sums. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set RadiusExercises
open Chapter02 (seqLower seqUpper)
open Chapter03 (PowerSeriesTerms PowerConverges PowerConditional)
open scoped Topology NNReal ENNReal

private def alternatingSizes (n : ℕ) : ℝ := if Even n then 1 else 2

private theorem sizesBound (n : ℕ) : 1 ≤ alternatingSizes n ∧ alternatingSizes n ≤ 2 := by
  by_cases h : Even n <;> norm_num [alternatingSizes, h]

private theorem sizeRoots :
    Tendsto (fun n => |alternatingSizes n| ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (2 : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using (tendsto_const_nhds (x := (2 : ℝ))).rpow
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)) (Or.inl (by norm_num))
  refine tendsto_const_nhds.squeeze ht ?_ ?_
  · intro n
    exact Real.one_le_rpow ((sizesBound n).1.trans (le_abs_self _)) (by positivity)
  · intro n
    have hp := zero_lt_one.trans_le (sizesBound n).1
    dsimp only
    rw [abs_of_pos hp]
    exact Real.rpow_le_rpow hp.le (sizesBound n).2 (by positivity)

private theorem sizeRadius : SeriesRadius alternatingSizes = (ENNReal.ofReal 1)⁻¹ := by
  apply Chapter03.exercise_3_6_25_f
  refine (ENNReal.tendsto_ofReal sizeRoots).congr' (Eventually.of_forall fun n => ?_)
  rw [← Real.norm_eq_abs, ← coe_nnnorm, ← NNReal.coe_rpow, ENNReal.ofReal_coe_nnreal]

private theorem sizeRatios :
    seqLower (fun n => |alternatingSizes (n + 1) / alternatingSizes n|) < 1 ∧
      1 < seqUpper (fun n => |alternatingSizes (n + 1) / alternatingSizes n|) := by
  have hl : ((1 / 2 : ℝ) : EReal) < 1 := EReal.coe_lt_coe_iff.mpr (by norm_num)
  have hu : (1 : EReal) < ((2 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by norm_num)
  refine ⟨lt_of_le_of_lt (Chapter02.ExtremeLimits.lower_le ?_) hl,
    lt_of_lt_of_le hu (Chapter02.ExtremeLimits.le_upper ?_)⟩
  · refine Nat.frequently_odd.mono fun n hn => ?_
    have h := Nat.not_even_iff_odd.mpr hn
    norm_num [alternatingSizes, h, Nat.even_add_one.mpr h]
  · refine Nat.frequently_even.mono fun n hn => ?_
    have h : ¬ Even (n + 1) := fun he => (Nat.even_add_one.mp he) hn
    norm_num [alternatingSizes, h, hn]

theorem exercise_10_2_5 :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧
      Tendsto (fun n => |a n| ^ (1 / (n : ℝ))) atTop (𝓝 1) ∧
      SeriesRadius a = (ENNReal.ofReal 1)⁻¹ ∧
      (¬ ∃ L : ℝ, Tendsto (fun n => |a n / a (n + 1)|) atTop (𝓝 L)) ∧
      ¬ Tendsto (fun n => |a n / a (n + 1)|) atTop atTop := by
  let q := fun n => |alternatingSizes (n + 1) / alternatingSizes n|
  have hshift : (fun n => |alternatingSizes n / alternatingSizes (n + 1)|) =
      fun n => q (n + 1) := by
    funext n
    simp only [q, alternatingSizes, Nat.even_add_one, not_not]
  refine ⟨alternatingSizes, fun n => zero_lt_one.trans_le (sizesBound n).1,
    sizeRoots, sizeRadius, ?_, ?_⟩
  · rintro ⟨L, hL⟩
    rw [hshift] at hL
    have ht := (tendsto_add_atTop_iff_nat (f := q) 1).mp hL
    obtain ⟨hu, hl⟩ := (Chapter02.theorem_2_48 q L).mp ht
    exact (sizeRatios.1.trans sizeRatios.2).ne (hl.trans hu.symm)
  · intro h
    rw [hshift] at h
    have ht := (tendsto_add_atTop_iff_nat (f := q) 1).mp h
    exact sizeRatios.1.not_ge (le_top.trans_eq ((Chapter02.exercise_2_13_6 q).mp ht).2.symm)

abbrev RootLimitWithoutAReverseRatioLimit := exercise_10_2_5

theorem exercise_10_2_6 :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ SeriesRadius a = 1 ∧
      seqLower (fun n => |a (n + 1) / a n|) < (SeriesRadius a : EReal) ∧
      (SeriesRadius a : EReal) < seqUpper (fun n => |a (n + 1) / a n|) := by
  have hr : SeriesRadius alternatingSizes = 1 := by simpa using sizeRadius
  refine ⟨alternatingSizes, fun n => zero_lt_one.trans_le (sizesBound n).1, hr, ?_⟩
  rw [hr, EReal.coe_ennreal_one]
  exact sizeRatios

abbrev RadiusStrictlyBetweenForwardRatioExtremes := exercise_10_2_6

/-- The terms with even exponent form an alternating harmonic series at
both endpoints. The odd terms vanish, so no rearrangement is involved. -/
theorem exercise_10_2_7 :
    ∃ a : ℕ → ℝ, (∀ k, a (2 * k) = (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 1)) ∧
      a (2 * k + 1) = 0) ∧ SeriesRadius a = 1 ∧
      PowerConditional a 1 ∧ PowerConditional a (-1) := by
  let u : ℕ → ℝ := fun k => (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 1))
  let a := evenSlots u
  have hc (x : ℝ) (hx : x ^ 2 = 1) : PowerConditional a x := by
    have he : PowerSeriesTerms a x = evenSlots u := by
      unfold a
      rw [evenTerms]
      simp only [pow_mul, hx, one_pow, mul_one]
    have hmag : (fun k => |evenSlots u k|) = evenSlots (fun k => |u k|) := by
      funext k
      by_cases h : k % 2 = 0 <;> simp [evenSlots, h]
    unfold PowerConditional PowerConverges
    rw [Chapter03.powerAbsoluteIffOrdered, he, hmag]
    simp only [evenSum]
    exact Chapter03.example_3_17_harmonic
  have h := hc 1 (by norm_num)
  refine ⟨a, ?_, le_antisymm ?_ ?_, h, hc (-1) (by norm_num)⟩
  · intro k
    unfold a evenSlots
    rw [if_pos (show 2 * k % 2 = 0 by omega), show 2 * k / 2 = k by omega,
      if_neg (show (2 * k + 1) % 2 ≠ 0 by omega)]
    exact ⟨rfl, rfl⟩
  · refine le_of_not_gt fun hr => h.2 (Chapter03.powerAbsoluteInside ?_)
    simpa only [abs_one, ENNReal.ofReal_one] using hr
  · simpa only [abs_one, ENNReal.ofReal_one] using Chapter03.PowerConverges.le_radius h.1

abbrev AlternatingEvenHarmonicsAreConditionalAtBothEnds := exercise_10_2_7

/-- Use the left-only witness of Exercise 3.6.25(h), with coefficients
`1 / (n + 1) / (√2)^n`, and identify its entire convergence set. -/
theorem exercise_10_2_8 :
    ∃ a : ℕ → ℝ, SeriesRadius a = ENNReal.ofReal (Real.sqrt 2) ∧
      ConvergenceSet a 0 = Ico (-Real.sqrt 2) (Real.sqrt 2) := by
  let r := Real.sqrt 2
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨a, ha, hl, hu⟩ := (Chapter03.exercise_3_6_25_h r hr).2.2.1
  refine ⟨a, ha, ?_⟩
  ext x
  change PowerConverges a (x - 0) ↔ -r ≤ x ∧ x < r
  rw [sub_zero]
  constructor
  · intro hx
    have hb := (Chapter03.PowerConverges.le_radius hx).trans_eq ha
    rw [ENNReal.ofReal_le_ofReal_iff hr.le, abs_le] at hb
    exact ⟨hb.1, hb.2.lt_of_ne (fun e => hu (e ▸ hx))⟩
  · rintro ⟨hx, hy⟩
    rcases hx.eq_or_lt with e | h
    · rw [← e]
      exact hl.1
    · apply Chapter03.PowerAbsolutely.converges
      apply Chapter03.powerAbsoluteInside
      rw [ha, ENNReal.ofReal_lt_ofReal_iff hr, abs_lt]
      exact ⟨h, hy⟩

abbrev LeftClosedRightOpenSquareRootTwoInterval := exercise_10_2_8

end Bruckner.ElementaryRealAnalysis.Chapter10
