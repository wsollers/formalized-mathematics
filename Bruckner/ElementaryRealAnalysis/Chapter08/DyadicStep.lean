import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannSufficiency
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic.Ring

/-! Exercise 8.2.16, PDF 517 (printed 495). Each argument in (0,1] is
rounded up to the nearest power of one half. The tagged-sum conclusion
of Theorem 8.1 applies, not its hypothesis of continuity. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

local notation "q" => (1 / 2 : ℝ)

private theorem dyadicShell {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    ∃ n : ℕ, x ∈ Ioc (q ^ (n + 1)) (q ^ n) :=
  exists_nat_pow_near_of_lt_one hx.1 hx.2 (by norm_num : 0 < q) (by norm_num)

private theorem dyadicAnti : StrictAnti (fun n : ℕ => q ^ n) :=
  pow_right_strictAnti₀ (by norm_num : 0 < q) (by norm_num)

def exercise_8_2_16_function (x : ℝ) : ℝ := by
  classical
  exact if hx : x ∈ Ioc (0 : ℝ) 1 then q ^ (dyadicShell hx).choose else 0

abbrev DyadicStep := exercise_8_2_16_function

theorem exercise_8_2_16_values :
    DyadicStep 0 = 0 ∧
      ∀ n : ℕ, ∀ x ∈ Ioc (q ^ (n + 1)) (q ^ n), DyadicStep x = q ^ n := by
  constructor
  · simp [DyadicStep, exercise_8_2_16_function]
  intro n x hx
  have hx' : x ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_trans (pow_pos (by norm_num : 0 < q) _) hx.1,
      hx.2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have hm := (dyadicShell hx').choose_spec
  have he : (dyadicShell hx').choose = n := by
    rcases lt_trichotomy (dyadicShell hx').choose n with h | h | h
    · exact False.elim ((dyadicAnti.antitone (Nat.succ_le_of_lt h)).not_gt
        (hm.1.trans_le hx.2))
    · exact h
    · exact False.elim ((dyadicAnti.antitone (Nat.succ_le_of_lt h)).not_gt
        (hx.1.trans_le hm.2))
  simp only [DyadicStep, exercise_8_2_16_function, dif_pos hx', he]

abbrev DyadicStepValues := exercise_8_2_16_values

private theorem dyadicBounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |DyadicStep x| ≤ 2 * x ∧ |DyadicStep x| ≤ 1 := by
  rcases hx.1.eq_or_lt with h | h
  · subst x
    simp [DyadicStepValues.1]
  obtain ⟨n, hn⟩ := dyadicShell ⟨h, hx.2⟩
  rw [DyadicStepValues.2 n x hn, abs_of_pos (pow_pos (by norm_num : 0 < q) n)]
  have hl := hn.1
  rw [pow_succ] at hl
  exact ⟨by linarith only [hl], pow_le_one₀ (by norm_num) (by norm_num)⟩

private theorem dyadicContinuousAtZero :
    ContinuousWithinAt DyadicStep (Icc (0 : ℝ) 1) 0 := by
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro x hx hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1] at hd
  rw [Real.dist_eq, DyadicStepValues.1, sub_zero]
  exact (dyadicBounds hx).1.trans_lt (by linarith only [hd])

private theorem dyadicJump (n : ℕ) :
    ¬ ContinuousWithinAt DyadicStep (Icc (0 : ℝ) 1) (q ^ (n + 1)) := by
  intro hc
  have hgap : q ^ (n + 1) < q ^ n := dyadicAnti (Nat.lt_succ_self n)
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp hc _ (sub_pos.mpr hgap)
  obtain ⟨y, hy, hy'⟩ := exists_between (lt_min hgap (lt_add_of_pos_right _ hδ))
  obtain ⟨hu, hd⟩ := lt_min_iff.mp hy'
  have hym : y ∈ Icc (0 : ℝ) 1 :=
    ⟨((pow_pos (by norm_num : 0 < q) _).trans hy).le,
      hu.le.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have hnear : dist y (q ^ (n + 1)) < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy)]
    linarith only [hd]
  have hbad := h hym hnear
  rw [Real.dist_eq, DyadicStepValues.2 n y ⟨hy, hu.le⟩,
    DyadicStepValues.2 (n + 1) _ ⟨dyadicAnti (Nat.lt_succ_self (n + 1)), le_rfl⟩,
    abs_of_pos (sub_pos.mpr hgap)] at hbad
  exact (lt_irrefl _) hbad

theorem exercise_8_2_16_discontinuities :
    {x ∈ Icc (0 : ℝ) 1 | ¬ ContinuousWithinAt DyadicStep (Icc 0 1) x} =
      range (fun n : ℕ => q ^ (n + 1)) := by
  ext x
  constructor
  · rintro ⟨hx, hd⟩
    by_contra hmiss
    apply hd
    rcases hx.1.eq_or_lt with h | h
    · subst x
      exact dyadicContinuousAtZero
    obtain ⟨n, hn⟩ := dyadicShell ⟨h, hx.2⟩
    have hr : ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] x, y ≤ q ^ n := by
      cases n with
      | zero =>
        filter_upwards [self_mem_nhdsWithin] with y hy
        simpa only [pow_zero] using hy.2
      | succ k =>
        have hu : x < q ^ (k + 1) := lt_of_le_of_ne hn.2 (fun he => hmiss ⟨k, he.symm⟩)
        filter_upwards [(eventually_lt_nhds hu).filter_mono nhdsWithin_le_nhds] with y hy
        exact hy.le
    refine (continuousWithinAt_const (b := q ^ n)).congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [hr, (eventually_gt_nhds hn.1).filter_mono nhdsWithin_le_nhds] with y hu hl
    exact DyadicStepValues.2 n y ⟨hl, hu⟩
  · rintro ⟨n, rfl⟩
    exact ⟨⟨(pow_pos (by norm_num : 0 < q) _).le, pow_le_one₀ (by norm_num) (by norm_num)⟩,
      dyadicJump n⟩

abbrev DyadicStepDiscontinuities := exercise_8_2_16_discontinuities

theorem exercise_8_2_16_cardinality :
    let E := {x ∈ Icc (0 : ℝ) 1 | ¬ ContinuousWithinAt DyadicStep (Icc 0 1) x}
    E.Countable ∧ E.Infinite ∧ Cardinal.mk E = Cardinal.aleph0 := by
  rw [DyadicStepDiscontinuities]
  have hi : Function.Injective (fun n : ℕ => q ^ (n + 1)) :=
    fun _ _ h => Nat.succ.inj (dyadicAnti.injective h)
  exact ⟨countable_range _, infinite_range_of_injective hi,
    (Cardinal.mk_range_eq _ hi).trans Cardinal.mk_nat⟩

abbrev DyadicStepHasCountablyManyJumps := exercise_8_2_16_cardinality

private theorem dyadicHalf {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    DyadicStep (x / 2) = DyadicStep x / 2 := by
  obtain ⟨n, hn⟩ := dyadicShell hx
  have hh : x / 2 ∈ Ioc (q ^ (n + 1 + 1)) (q ^ (n + 1)) := by
    constructor
    · rw [pow_succ q (n + 1)]
      linarith only [hn.1]
    · rw [pow_succ q n]
      linarith only [hn.2]
  rw [DyadicStepValues.2 (n + 1) _ hh, DyadicStepValues.2 n _ hn, pow_succ]
  ring

theorem exercise_8_2_16 : HasRiemannIntegral DyadicStep 0 1 (2 / 3) := by
  have hn : Chapter06.IsNullSet
      {x ∈ Icc (0 : ℝ) 1 | ¬ ContinuousWithinAt DyadicStep (Icc 0 1) x} :=
    (Chapter06.definition_6_30_iff _).mpr (DyadicStepHasCountablyManyJumps.1.measure_zero volume)
  obtain ⟨hi, ht⟩ := bounded_ae_hasRiemannIntegral (f := DyadicStep) zero_lt_one
    ⟨1, fun _ hx => (dyadicBounds hx).2⟩ hn
  -- Halving the argument halves the height, so the first half contributes I/4.
  have hs : (∫ x in (0 : ℝ)..1, DyadicStep (x / 2)) =
      ∫ x in (0 : ℝ)..1, DyadicStep x / 2 :=
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      (fun _ hx => dyadicHalf ⟨hx.1, hx.2.le⟩)
  rw [intervalIntegral.integral_comp_div DyadicStep (by norm_num : (2 : ℝ) ≠ 0),
    zero_div, smul_eq_mul, intervalIntegral.integral_div] at hs
  have hr : (∫ x in q..1, DyadicStep x) = ∫ _ in q..1, (1 : ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : q ≤ 1)
    intro x hx
    have hx' : x ∈ Ioc q 1 := ⟨hx.1, hx.2.le⟩
    simpa only [pow_zero] using DyadicStepValues.2 0 x (by simpa using hx')
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hr
  have hm : q ∈ uIcc (0 : ℝ) 1 := mem_uIcc_of_le (by norm_num) (by norm_num)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (uIcc_subset_uIcc_left hm)) (hi.mono_set (uIcc_subset_uIcc_right hm))
  have hval : (∫ x in (0 : ℝ)..1, DyadicStep x) = 2 / 3 := by
    linarith only [hs, hr, hadd]
  rwa [hval] at ht

abbrev DyadicStepTaggedIntegral := exercise_8_2_16

end

end Bruckner.ElementaryRealAnalysis.Chapter08
