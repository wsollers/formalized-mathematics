import Bruckner.ElementaryRealAnalysis.Chapter02.ConvergenceExercises

/-!
# §2.5 · Infinite limits (PDF 69–71) and Note 18

The two infinite directions are filters, not additional real values. In
2.5.6 the denominator is `x n + 1`, not the next term. Its eventual
positivity ensures that arbitrary choices at earlier poles are immaterial.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Topology

theorem definition_2_9 (s : ℕ → ℝ) :
    Tendsto s atTop atTop ↔ ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, M ≤ s n := by
  simp only [tendsto_atTop, eventually_atTop]

abbrev PositiveInfinityTailCriterion := definition_2_9

theorem p069_l20 (s : ℕ → ℝ) (hs : Tendsto s atTop atTop) : p064_l26_divergent s := by
  rintro ⟨L, hL⟩
  exact not_tendsto_nhds_of_tendsto_atTop hs L hL

abbrev InfiniteGrowthExcludesFiniteLimit := p069_l20

theorem p070_l04 (s : ℕ → ℝ) :
    Tendsto s atTop atTop ↔ ∀ M : ℝ, 0 < M → ∃ N : ℕ, ∀ n ≥ N, M ≤ s n := by
  rw [definition_2_9]
  refine ⟨fun h M _ => h M, ?_⟩
  intro h M
  obtain ⟨N, hN⟩ := h (max M 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  exact ⟨N, fun n hn => (le_max_left _ _).trans (hN n hn)⟩

abbrev PositiveThresholdsSuffice := p070_l04

theorem p070_l14 (x M : ℝ) (hx : 0 < x) (hm : M + 1 ≤ x) :
    (x ^ 2 + 1) / (x + 1) = x + 1 / (x + 1) - x / (x + 1) ∧
    x / (x + 1) < 1 ∧ M ≤ (x ^ 2 + 1) / (x + 1) := by
  refine ⟨by field_simp <;> ring, (div_lt_iff₀ (by positivity)).mpr (by linarith), ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ x + 1 by positivity)]

abbrev QuadraticOverLinearGrowthEstimate := p070_l14

theorem example_2_10 :
    Tendsto (fun n : ℕ => ((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) + 1)) atTop atTop := by
  apply (definition_2_9 _).mpr
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt (M + 1)
  refine ⟨N, ?_⟩
  intro n hn
  have h : M + 1 ≤ (n : ℝ) + 1 := by linarith [show (N : ℝ) ≤ n by exact_mod_cast hn]
  exact (p070_l14 _ M (by positivity) h).2.2

abbrev QuadraticOverLinearDiverges := example_2_10

theorem exercise_2_5_1 (s : ℕ → ℝ) :
    Tendsto s atTop atBot ↔ ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, s n ≤ M := by
  simp only [tendsto_atBot, eventually_atTop]

abbrev NegativeInfinityTailCriterion := exercise_2_5_1

theorem exercise_2_5_2 : Tendsto (fun n : ℕ => (n + 1 : ℝ) ^ 2) atTop atTop := by
  apply (definition_2_9 _).mpr
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt M
  refine ⟨N, ?_⟩
  intro n hn
  nlinarith [show (N : ℝ) ≤ n by exact_mod_cast hn, show (0 : ℝ) ≤ n by positivity]

abbrev SquaresExceedEveryThreshold := exercise_2_5_2

theorem p069_l16 : p064_l26_divergent (fun n : ℕ => (n + 1 : ℝ) ^ 2) := by
  exact p069_l20 _ exercise_2_5_2

abbrev CountingSquaresHaveNoFiniteLimit := p069_l16

theorem exercise_2_5_3 :
    Tendsto (fun n : ℕ => ((n + 1 : ℝ) ^ 3 + 1) / ((n + 1 : ℝ) ^ 2 + 1))
      atTop atTop := by
  apply (definition_2_9 _).mpr
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt M
  refine ⟨N, ?_⟩
  intro n hn
  have h : M ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
  apply (le_div_iff₀ (by positivity)).mpr
  have hpos : 0 ≤ (n + 1 : ℝ) ^ 2 + 1 := by positivity
  exact (mul_le_mul_of_nonneg_right h hpos).trans
    (by nlinarith [show (0 : ℝ) ≤ n by positivity])

abbrev CubicOverQuadraticExceedsEveryThreshold := exercise_2_5_3

theorem exercise_2_5_4 (s : ℕ → ℝ) (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => -s n) atTop atBot := by
  exact tendsto_neg_atTop_atBot.comp hs

abbrev NegationReversesInfiniteGrowth := exercise_2_5_4

theorem exercise_2_5_5 (s : ℕ → ℝ) (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => (s n) ^ 2) atTop atTop := by
  exact (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hs

abbrev SquaringPreservesInfiniteGrowth := exercise_2_5_5

theorem exercise_2_5_6 (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) :
    (∀ᶠ n in atTop, 0 < x n + 1) ∧
    Tendsto (fun n => x n / (x n + 1)) atTop (𝓝 1) := by
  have h : Tendsto (fun n => x n + 1) atTop atTop := tendsto_atTop_add_const_right _ _ hx
  have hpos := h.eventually_gt_atTop 0
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp h)
  rw [sub_zero] at ht
  refine ⟨hpos, ht.congr' ?_⟩
  filter_upwards [hpos] with n hn
  change 1 - (x n + 1)⁻¹ = x n / (x n + 1)
  field_simp <;> ring

abbrev InfiniteGrowthGivesRatioLimitOne := exercise_2_5_6

theorem exercise_2_5_6_converse :
    ∃ x : ℕ → ℝ, (∀ n, x n = 1 / (n + 1 : ℝ)) ∧ (∀ n, 0 < x n) ∧
      Tendsto (fun n => x n / (x n + 1)) atTop (𝓝 0) ∧ ¬ Tendsto x atTop atTop := by
  refine ⟨fun n => 1 / (n + 1 : ℝ), fun _ => rfl, fun _ => by positivity, ?_,
    not_tendsto_atTop_of_tendsto_nhds exercise_2_4_1⟩
  simpa only [zero_div] using
    exercise_2_4_1.div (exercise_2_4_1.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)

abbrev ConvergentRatioDoesNotImplyInfiniteGrowth := exercise_2_5_6_converse

theorem exercise_2_5_7 (s : ℕ → ℝ) (hpos : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => 1 / s n) atTop atTop := by
  have h : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall hpos⟩
  simpa only [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp h

abbrev PositiveNullSequenceHasGrowingReciprocals := exercise_2_5_7

theorem exercise_2_5_7_converse (s : ℕ → ℝ)
    (h : Tendsto (fun n => 1 / s n) atTop atTop) : Tendsto s atTop (𝓝 0) := by
  simpa only [Function.comp_def, one_div, inv_inv] using tendsto_inv_atTop_zero.comp h

abbrev GrowingReciprocalsGiveZeroLimit := exercise_2_5_7_converse

theorem note_2_5_6 (x : ℕ → ℝ) (hpos : ∀ n, 0 < x n)
    (h : Tendsto (fun n => x n / (x n + 1)) atTop (𝓝 1)) : Tendsto x atTop atTop := by
  have ht : Tendsto (fun n => 1 / (x n + 1)) atTop (𝓝 0) := by
    have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_self] at h'
    apply h'.congr
    intro n
    have hn := hpos n
    field_simp <;> ring
  have hs := exercise_2_5_7 (fun n => 1 / (x n + 1))
    (fun n => by have hn := hpos n; positivity) ht
  have hx : Tendsto (fun n => x n + 1) atTop atTop := by
    simpa only [one_div, inv_inv] using hs
  simpa only [add_neg_cancel_right] using tendsto_atTop_add_const_right atTop (-1 : ℝ) hx

abbrev PositiveRatioLimitOneImpliesInfiniteGrowth := note_2_5_6

theorem exercise_2_5_8 (s : ℕ → ℝ) (α : ℝ) (hα : 1 < α)
    (hpos : ∀ n, 0 < s n) (hstep : ∀ n, α * s n < s (n + 1)) : Tendsto s atTop atTop := by
  have h : Tendsto (fun n : ℕ => α ^ n * s 0) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hα).atTop_mul_const (hpos 0)
  refine tendsto_atTop_mono ?_ h
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hα.le)).trans (hstep n).le

abbrev GrowthByFixedFactorAboveOne := exercise_2_5_8

theorem exercise_2_5_9 (M : ℝ) :
    (∃ N : ℕ, ∀ n ≥ N, M < (-1 : ℝ) ^ (n + 1)) ↔ M < -1 := by
  constructor
  · rintro ⟨N, h⟩
    have h' := h (2 * N) (by omega)
    rw [pow_succ, pow_mul] at h'
    norm_num at h'
    exact h'
  · intro h
    refine ⟨0, fun n _ => h.trans_le ?_⟩
    exact (abs_le.mp (abs_neg_one_pow (α := ℝ) (n + 1)).le).1

abbrev StrictLowerThresholdsForAlternatingSigns := exercise_2_5_9

theorem p071_l20 : ¬ Tendsto (fun n : ℕ => (-1 : ℝ) ^ (n + 1)) atTop atTop := by
  intro h
  have h' := (exercise_2_5_9 0).mp (eventually_atTop.mp (h.eventually_gt_atTop 0))
  norm_num at h'

abbrev AlternatingSignsDoNotGrowToInfinity := p071_l20

/-- Coefficient `a i` multiplies the power `p - (i + 1)`, starting at `p - 1`. -/
theorem exercise_2_5_10 (p : ℕ) (hp : 0 < p) (a : ℕ → ℝ) :
    Tendsto (fun n : ℕ => (n + 1 : ℝ) ^ p +
      ∑ i ∈ Finset.range p, a i * (n + 1 : ℝ) ^ (p - (i + 1))) atTop atTop := by
  have hsum : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range p,
      a i * (1 / (n + 1 : ℝ)) ^ (i + 1)) atTop (𝓝 (∑ _i ∈ Finset.range p, (0 : ℝ))) := by
    apply tendsto_finsetSum
    intro i _
    simpa only [zero_pow (Nat.succ_ne_zero i), mul_zero] using
      (exercise_2_4_1.pow (i + 1)).const_mul (a i)
  rw [Finset.sum_const_zero] at hsum
  have hfac := (tendsto_const_nhds (x := (1 : ℝ))).add hsum
  rw [add_zero] at hfac
  have hg : Tendsto (fun n : ℕ => (n + 1 : ℝ) ^ p) atTop atTop :=
    (tendsto_pow_atTop hp.ne').comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  apply (hg.atTop_mul_pos zero_lt_one hfac).congr
  intro n
  rw [mul_add, mul_one, Finset.mul_sum]
  apply congrArg (fun y : ℝ => (n + 1 : ℝ) ^ p + y)
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i + 1 ≤ p := Finset.mem_range.mp hi
  have he : (n + 1 : ℝ) ^ p = (n + 1 : ℝ) ^ (p - (i + 1)) * (n + 1 : ℝ) ^ (i + 1) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [he, div_pow, one_pow]
  field_simp <;> ring

abbrev PositiveDegreeMonicPolynomialGrowth := exercise_2_5_10

end Bruckner.ElementaryRealAnalysis.Chapter02
