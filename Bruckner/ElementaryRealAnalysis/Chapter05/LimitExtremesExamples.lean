import Bruckner.ElementaryRealAnalysis.Chapter05.LimitExtremes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.Floor

/-! §5.3. Examples with oscillations, dense level sets and jumps. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Filter Set
open scoped Topology Real

namespace LimitExtremes

noncomputable def peak (n : ℕ) : ℝ := π / 2 + n * (2 * π)

theorem peak_atTop : Tendsto peak atTop atTop := by
  have h : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  exact tendsto_atTop_add_const_left _ (π / 2)
    (h.atTop_mul_const (mul_pos zero_lt_two Real.pi_pos))

theorem inverse_peaks :
    Tendsto (fun n => (peak n)⁻¹) atTop (𝓝[(Set.univ : Set ℝ) \ {0}] 0) := by
  refine (tendsto_inv_atTop_nhdsGT_zero.comp peak_atTop).mono_right (nhdsWithin_mono _ ?_)
  intro y hy
  exact ⟨mem_univ _, (show (0 : ℝ) < y from hy).ne'⟩

theorem peak_sine (n : ℕ) : Real.sin (peak n) = 1 := by
  rw [peak, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

theorem fract_sides (n : ℤ) :
    Tendsto (fun y : ℝ => ((Int.fract y : ℝ) : EReal)) (𝓝[>] (n : ℝ)) (𝓝 0) ∧
    Tendsto (fun y : ℝ => ((Int.fract y : ℝ) : EReal)) (𝓝[<] (n : ℝ)) (𝓝 1) := by
  have hr : Tendsto (Int.fract : ℝ → ℝ) (𝓝[>] (n : ℝ)) (𝓝 0) :=
    (tendsto_fract_right' (α := ℝ) n).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  exact ⟨EReal.tendsto_coe.mpr hr, EReal.tendsto_coe.mpr (tendsto_fract_left' (α := ℝ) n)⟩

theorem rational_frequencies (x : ℝ) :
    ((∃ᶠ y in 𝓝[>] x, y ∈ Chapter04.RationalPoints) ∧
      (∃ᶠ y in 𝓝[>] x, y ∉ Chapter04.RationalPoints)) ∧
    ((∃ᶠ y in 𝓝[<] x, y ∈ Chapter04.RationalPoints) ∧
      (∃ᶠ y in 𝓝[<] x, y ∉ Chapter04.RationalPoints)) := by
  have h := Chapter04.example_4_2_5.2
  exact ⟨⟨(nhdsGT_basis x).frequently_iff.mpr fun b hb => (h x b hb).1,
    (nhdsGT_basis x).frequently_iff.mpr fun b hb => (h x b hb).2⟩,
    ⟨(nhdsLT_basis x).frequently_iff.mpr fun a ha => (h a x ha).1,
    (nhdsLT_basis x).frequently_iff.mpr fun a ha => (h a x ha).2⟩⟩

theorem cluster_of_frequent_equality {l : Filter ℝ} {f g : ℝ → EReal} {a : EReal}
    (hg : Tendsto g l (𝓝 a)) (h : ∃ᶠ y in l, f y = g y) :
    MapClusterPt a l f := by
  apply mapClusterPt_iff_frequently.mpr
  intro S hS
  have hm : ∀ᶠ y in l, g y ∈ S := hg hS
  exact (h.and_eventually hm).mono fun y hy => hy.1.symm ▸ hy.2

end LimitExtremes

open LimitExtremes

theorem exercise_5_3_2_a :
    limsup (fun y : ℝ => (Real.sin (y⁻¹) : EReal)) (𝓝[(Set.univ : Set ℝ) \ {0}] 0) = 1 := by
  apply le_antisymm
  · exact limsup_le_of_le (h := Eventually.of_forall fun y =>
      EReal.coe_le_coe_iff.mpr (Real.sin_le_one (y⁻¹)))
  · have ht : Tendsto ((fun y : ℝ => (Real.sin (y⁻¹) : EReal)) ∘ (fun n => (peak n)⁻¹))
        atTop (𝓝 1) := by
      simp only [Function.comp_def, inv_inv, peak_sine, EReal.coe_one]
      exact tendsto_const_nhds
    exact (MapClusterPt.of_comp inverse_peaks ht.mapClusterPt).le_limsup

abbrev UpperLimitOfSineOfReciprocal := exercise_5_3_2_a

theorem exercise_5_3_2_b :
    limsup (fun y : ℝ => (↑(y * Real.sin (y⁻¹)) : EReal))
      (𝓝[(Set.univ : Set ℝ) \ {0}] 0) = 0 := by
  haveI : (𝓝[(Set.univ : Set ℝ) \ {0}] 0).NeBot := by
    rw [← p285_l11, Chapter04.example_4_6_4]
    exact mem_univ _
  have ht : Tendsto (fun y : ℝ => y * Real.sin (y⁻¹))
      (𝓝[(Set.univ : Set ℝ) \ {0}] 0) (𝓝 0) := by
    apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro y _ hy
    simp only [Real.dist_eq, sub_zero, abs_mul] at hy ⊢
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg y) (Real.abs_sin_le_one _)) hy
  exact (EReal.tendsto_coe.mpr ht).limsup_eq

abbrev UpperLimitOfDampedReciprocalSine := exercise_5_3_2_b

theorem exercise_5_3_2_c :
    limsup (fun y : ℝ => (↑(y⁻¹ * Real.sin (y⁻¹)) : EReal))
      (𝓝[(Set.univ : Set ℝ) \ {0}] 0) = ⊤ := by
  have ht : Tendsto ((fun y : ℝ => (↑(y⁻¹ * Real.sin (y⁻¹)) : EReal)) ∘
      (fun n => (peak n)⁻¹)) atTop (𝓝 ⊤) := by
    simp only [Function.comp_def, inv_inv, peak_sine, mul_one]
    exact EReal.tendsto_coe_nhds_top_iff.mpr peak_atTop
  exact top_le_iff.mp (MapClusterPt.of_comp inverse_peaks ht.mapClusterPt).le_limsup

abbrev UpperLimitOfAmplifiedReciprocalSine := exercise_5_3_2_c

theorem exercise_5_3_4 :
    ∃ f : ℝ → ℝ, liminf (fun y => (f y : EReal)) (𝓝[(Set.univ : Set ℝ) \ {0}] 0) = 0 ∧
      limsup (fun y => (f y : EReal)) (𝓝[(Set.univ : Set ℝ) \ {0}] 0) = 1 := by
  refine ⟨Int.fract, ?_⟩
  have h := fract_sides 0
  rw [Int.cast_zero] at h
  rw [split_puncture, univ_inter, univ_inter, liminf_sup_filter, limsup_sup_filter,
    h.1.liminf_eq, h.2.liminf_eq, h.1.limsup_eq, h.2.limsup_eq]
  exact ⟨inf_eq_left.mpr zero_le_one, sup_eq_right.mpr zero_le_one⟩

abbrev FractionalPartHasExtremesZeroAndOne := exercise_5_3_4

/-- Use the reciprocal on the rationals and a different constant on each
irrational half-line. Both branches occur in every one-sided interval. -/
theorem exercise_5_3_7 :
    ∃ f : ℝ → ℝ,
      liminf (fun y => (f y : EReal)) (𝓝[>] 0) = 0 ∧
      limsup (fun y => (f y : EReal)) (𝓝[>] 0) = ⊤ ∧
      liminf (fun y => (f y : EReal)) (𝓝[<] 0) = ⊥ ∧
      limsup (fun y => (f y : EReal)) (𝓝[<] 0) = 1 := by
  classical
  let f : ℝ → ℝ := fun y =>
    if y ∈ Chapter04.RationalPoints then y⁻¹ else if 0 < y then 0 else 1
  obtain ⟨hr, hl⟩ := rational_frequencies 0
  have hp : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y := self_mem_nhdsWithin
  have hn : ∀ᶠ y in 𝓝[<] (0 : ℝ), y < 0 := self_mem_nhdsWithin
  have htop : MapClusterPt ⊤ (𝓝[>] (0 : ℝ)) (fun y => (f y : EReal)) := by
    refine cluster_of_frequent_equality
      (EReal.tendsto_coe_nhds_top_iff.mpr (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))) ?_
    exact hr.1.mono fun y hy => by simp only [f, if_pos hy]
  have hbot : MapClusterPt ⊥ (𝓝[<] (0 : ℝ)) (fun y => (f y : EReal)) := by
    refine cluster_of_frequent_equality
      (EReal.tendsto_coe_nhds_bot_iff.mpr (tendsto_inv_nhdsLT_zero (𝕜 := ℝ))) ?_
    exact hl.1.mono fun y hy => by simp only [f, if_pos hy]
  refine ⟨f, le_antisymm ?_ ?_, top_le_iff.mp htop.le_limsup,
    le_bot_iff.mp hbot.liminf_le, le_antisymm ?_ ?_⟩
  · refine liminf_le_of_frequently_le ?_
    exact (hr.2.and_eventually hp).mono fun y hy => by simp only [f, if_neg hy.1, if_pos hy.2, EReal.coe_zero, le_refl]
  · refine le_liminf_of_le (h := hp.mono fun y hy => EReal.coe_nonneg.mpr ?_)
    by_cases h : y ∈ Chapter04.RationalPoints
    · simpa only [f, if_pos h] using (inv_pos.mpr hy).le
    · simp only [f, if_neg h, if_pos hy, le_refl]
  · refine limsup_le_of_le (h := hn.mono fun y hy =>
      EReal.coe_le_coe_iff.mpr (show f y ≤ 1 from ?_))
    by_cases h : y ∈ Chapter04.RationalPoints
    · simpa only [f, if_pos h] using (inv_neg''.mpr hy).le.trans zero_le_one
    · simp only [f, if_neg h, if_neg hy.not_gt, le_refl]
  · refine le_limsup_of_frequently_le ?_
    exact (hl.2.and_eventually hn).mono fun y hy => by simp only [f, if_neg hy.1, if_neg hy.2.not_gt, EReal.coe_one, le_refl]

abbrev FourDistinctOneSidedExtremeLimits := exercise_5_3_7

theorem exercise_5_3_10 (x : ℝ) :
    let f := Chapter04.RationalPoints.indicator (fun _ => (1 : ℝ))
    liminf (fun y => (f y : EReal)) (𝓝[>] x) = 0 ∧
    limsup (fun y => (f y : EReal)) (𝓝[>] x) = 1 ∧
    liminf (fun y => (f y : EReal)) (𝓝[<] x) = 0 ∧
    limsup (fun y => (f y : EReal)) (𝓝[<] x) = 1 := by
  intro f
  have h01 : ∀ y, (f y : EReal) ∈ Icc (0 : EReal) 1 := by
    intro y
    by_cases hy : y ∈ Chapter04.RationalPoints
    · simp [f, hy]
    · simp [f, hy]
  have H (l : Filter ℝ) (h : (∃ᶠ y in l, y ∈ Chapter04.RationalPoints) ∧
      (∃ᶠ y in l, y ∉ Chapter04.RationalPoints)) :
      liminf (fun y => (f y : EReal)) l = 0 ∧ limsup (fun y => (f y : EReal)) l = 1 := by
    refine ⟨le_antisymm (liminf_le_of_frequently_le ?_)
        (le_liminf_of_le (h := Eventually.of_forall fun y => (h01 y).1)),
      le_antisymm (limsup_le_of_le (h := Eventually.of_forall fun y => (h01 y).2))
        (le_limsup_of_frequently_le ?_)⟩
    · exact h.2.mono fun y hy => by simp [f, hy]
    · exact h.1.mono fun y hy => by simp [f, hy]
  obtain ⟨hr, hl⟩ := rational_frequencies x
  exact ⟨(H _ hr).1, (H _ hr).2, H _ hl⟩

abbrev RationalIndicatorOneSidedExtremes := exercise_5_3_10

theorem exercise_5_3_11 :
    ∃ f : ℝ → ℝ, {x : ℝ | limsup (fun y => (f y : EReal)) (𝓝[<] x) >
      limsup (fun y => (f y : EReal)) (𝓝[>] x)}.Infinite := by
  have hi : (range ((↑) : ℤ → ℝ)).Infinite := infinite_range_of_injective Int.cast_injective
  refine ⟨Int.fract, hi.mono ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [mem_setOf_eq, (fract_sides n).1.limsup_eq, (fract_sides n).2.limsup_eq]
  exact zero_lt_one

abbrev LeftUpperLimitLargerAtEveryInteger := exercise_5_3_11

end Bruckner.ElementaryRealAnalysis.Chapter05
