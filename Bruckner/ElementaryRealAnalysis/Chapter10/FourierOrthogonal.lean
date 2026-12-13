import Bruckner.ElementaryRealAnalysis.Chapter10.Fourier
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! §10.8.1. Orthogonality and recovery of the real Fourier coefficients.
For integer frequencies the sum as well as the difference can vanish.
We use ordinary tagged integrals for the exercises and their interval
integral values for the finite sums and the uniform limit. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set Real Chapter08
open scoped Topology

private theorem taggedTrig {g : ℝ → ℝ} {v : ℝ} (hg : Continuous g)
    (h : (∫ t in -π..π, g t) = v) : HasRiemannIntegral g (-π) π v :=
  (riemannIntegral_iff (p533_l42 (neg_lt_self pi_pos) hg.continuousOn)).mpr h.symm

private theorem cosineMean (k : ℤ) :
    (∫ t in -π..π, cos (k * t)) = if k = 0 then 2 * π else 0 := by
  by_cases hk : k = 0
  · rw [if_pos hk]
    subst k
    simp only [Int.cast_zero, zero_mul, cos_zero, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  · rw [if_neg hk, intervalIntegral.integral_comp_mul_left cos (Int.cast_ne_zero.mpr hk),
      integral_cos, mul_neg, sin_neg, sin_int_mul_pi, neg_zero, sub_self, smul_zero]

private theorem signedModeProducts (k j : ℤ) :
    (∫ t in -π..π, cos (k * t) * cos (j * t)) +
      (∫ t in -π..π, sin (k * t) * sin (j * t)) = (if k - j = 0 then 2 * π else 0) ∧
    (∫ t in -π..π, cos (k * t) * cos (j * t)) -
      (∫ t in -π..π, sin (k * t) * sin (j * t)) = (if k + j = 0 then 2 * π else 0) := by
  have hc : Continuous (fun t : ℝ => cos (k * t) * cos (j * t)) := by fun_prop
  have hs : Continuous (fun t : ℝ => sin (k * t) * sin (j * t)) := by fun_prop
  constructor
  · rw [← intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
      ← cosineMean (k - j)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Int.cast_sub, sub_mul, cos_sub]
  · rw [← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
      ← cosineMean (k + j)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Int.cast_add, add_mul, cos_add]

theorem exercise_10_8_3_mixed (k i : ℤ) :
    HasRiemannIntegral (fun t => cos (k * t) * sin (i * t)) (-π) π 0 := by
  refine taggedTrig (by fun_prop) ?_
  have h := intervalIntegral.integral_comp_neg (a := -π) (b := π)
    (fun t : ℝ => cos (k * t) * sin (i * t))
  simp only [mul_neg, cos_neg, sin_neg, intervalIntegral.integral_neg, neg_neg] at h
  linarith

abbrev MixedIntegerModesAreAlwaysOrthogonal := exercise_10_8_3_mixed

theorem exercise_10_8_3_counterexample :
    ∃ k j : ℤ, k ≠ j ∧ k = -j ∧
      HasRiemannIntegral (fun t => sin (k * t) * sin (j * t)) (-π) π (-π) ∧
      HasRiemannIntegral (fun t => cos (k * t) * cos (j * t)) (-π) π π ∧
      (¬ HasRiemannIntegral (fun t => sin (k * t) * sin (j * t)) (-π) π 0) ∧
      ¬ HasRiemannIntegral (fun t => cos (k * t) * cos (j * t)) (-π) π 0 := by
  obtain ⟨hp, hm⟩ := signedModeProducts 1 (-1)
  rw [if_neg (by norm_num : (1 : ℤ) - -1 ≠ 0)] at hp
  rw [if_pos (by norm_num : (1 : ℤ) + -1 = 0)] at hm
  have hs : HasRiemannIntegral (fun t => sin ((1 : ℤ) * t) * sin ((-1 : ℤ) * t)) (-π) π (-π) :=
    taggedTrig (by fun_prop) (by linarith)
  have hc : HasRiemannIntegral (fun t => cos ((1 : ℤ) * t) * cos ((-1 : ℤ) * t)) (-π) π π :=
    taggedTrig (by fun_prop) (by linarith)
  exact ⟨1, -1, by norm_num, by norm_num, hs, hc,
    fun h => neg_ne_zero.mpr pi_ne_zero (exercise_8_2_2 hs h),
    fun h => pi_ne_zero (exercise_8_2_2 hc h)⟩

abbrev OppositeFrequenciesRefutePrintedOrthogonality := exercise_10_8_3_counterexample

theorem exercise_10_8_3_corrected {k j : ℤ} (hne : k ≠ j) (hopp : k ≠ -j) (i : ℤ) :
    HasRiemannIntegral (fun t => sin (k * t) * sin (j * t)) (-π) π 0 ∧
    HasRiemannIntegral (fun t => cos (k * t) * sin (i * t)) (-π) π 0 ∧
    HasRiemannIntegral (fun t => cos (k * t) * cos (j * t)) (-π) π 0 := by
  obtain ⟨hp, hm⟩ := signedModeProducts k j
  rw [if_neg (sub_ne_zero.mpr hne)] at hp
  rw [if_neg (by omega : k + j ≠ 0)] at hm
  refine ⟨taggedTrig (by fun_prop) ?_, exercise_10_8_3_mixed k i, taggedTrig (by fun_prop) ?_⟩
  all_goals linarith

abbrev OrthogonalityForDistinctAbsoluteFrequencies := @exercise_10_8_3_corrected

private theorem diagonalModes {k : ℤ} (hk : k ≠ 0) :
    (∫ t in -π..π, sin (k * t) ^ 2) = π ∧ (∫ t in -π..π, cos (k * t) ^ 2) = π := by
  obtain ⟨hp, hm⟩ := signedModeProducts k k
  rw [if_pos (sub_self k)] at hp
  rw [if_neg (by omega : k + k ≠ 0)] at hm
  simp only [sq]
  constructor <;> linarith

theorem exercise_10_8_4 {i k : ℤ} (hi : i ≠ 0) (hk : k ≠ 0) :
    HasRiemannIntegral (fun t => sin (k * t) ^ 2) (-π) π π ∧
    HasRiemannIntegral (fun t => cos (i * t) ^ 2) (-π) π π :=
  ⟨taggedTrig (by fun_prop) (diagonalModes hk).1, taggedTrig (by fun_prop) (diagonalModes hi).2⟩

abbrev NonzeroIntegerModesHaveSquareIntegralPi := @exercise_10_8_4

theorem exercise_10_8_4_zero :
    HasRiemannIntegral (fun t => sin (0 * t) ^ 2) (-π) π 0 ∧
    HasRiemannIntegral (fun t => cos (0 * t) ^ 2) (-π) π (2 * π) := by
  constructor
  · exact taggedTrig (by fun_prop) (by simp)
  · exact taggedTrig (by fun_prop) (by simp [smul_eq_mul] <;> ring)

abbrev ZeroModeSquareIntegralsAreZeroAndTwoPi := exercise_10_8_4_zero

private theorem mixedNat (k j : ℕ) :
    (∫ t in -π..π, cos (k * t) * sin (j * t)) = 0 := by
  simpa only [Int.cast_natCast] using
    (theorem_8_17_value (exercise_10_8_3_mixed k j)).2.symm

private theorem mixedNatRev (k j : ℕ) :
    (∫ t in -π..π, sin (k * t) * cos (j * t)) = 0 := by
  rw [← mixedNat j k]
  exact intervalIntegral.integral_congr fun _ _ => mul_comm _ _

private theorem positiveModeProducts (k j : ℕ) :
    (∫ t in -π..π, cos (((k + 1 : ℕ) : ℝ) * t) * cos (j * t)) =
      (if k + 1 = j then π else 0) ∧
    (∫ t in -π..π, sin (((k + 1 : ℕ) : ℝ) * t) * sin (j * t)) =
      (if k + 1 = j then π else 0) := by
  by_cases h : k + 1 = j
  · rw [if_pos h]
    subst j
    have hk : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
    obtain ⟨hs, hc⟩ := exercise_10_8_4 hk hk
    simpa only [Int.cast_natCast, sq] using
      And.intro (theorem_8_17_value hc).2.symm (theorem_8_17_value hs).2.symm
  · have hn : ((k + 1 : ℕ) : ℤ) ≠ (j : ℤ) := by omega
    obtain ⟨hs, _, hc⟩ := exercise_10_8_3_corrected hn (by omega) 0
    simpa only [Int.cast_natCast, if_neg h] using
      And.intro (theorem_8_17_value hc).2.symm (theorem_8_17_value hs).2.symm

theorem p653_l26 (a b : ℕ → ℝ) (n : ℕ) : Continuous (TrigPartial a b n) := by
  unfold TrigPartial p652_l07
  refine continuous_const.add (continuous_finsetSum (Finset.range n) fun k _ => ?_)
  fun_prop

abbrev TrigonometricPartialSumsAreContinuous := p653_l26

theorem p653_l33 (a b : ℕ → ℝ) (n : ℕ) (w : ℝ → ℝ) (hw : Continuous w) :
    (∫ t in -π..π, TrigPartial a b n t * w t) =
      a 0 / 2 * (∫ t in -π..π, w t) + ∑ k ∈ Finset.range n,
        (a (k + 1) * (∫ t in -π..π, cos (((k + 1 : ℕ) : ℝ) * t) * w t) +
         b (k + 1) * (∫ t in -π..π, sin (((k + 1 : ℕ) : ℝ) * t) * w t)) := by
  induction n with
  | zero =>
    simp only [TrigPartial, p652_l07, Finset.range_zero, Finset.sum_empty, add_zero,
      intervalIntegral.integral_const_mul]
  | succ n ih =>
    let c (t : ℝ) := a (n + 1) * (cos (((n + 1 : ℕ) : ℝ) * t) * w t)
    let s (t : ℝ) := b (n + 1) * (sin (((n + 1 : ℕ) : ℝ) * t) * w t)
    have hc : Continuous c := by unfold c; fun_prop
    have hs : Continuous s := by unfold s; fun_prop
    have he (t : ℝ) : TrigPartial a b (n + 1) t * w t =
        TrigPartial a b n t * w t + (c t + s t) := by
      simp only [TrigPartial, p652_l07, Finset.sum_range_succ, c, s, Nat.cast_add, Nat.cast_one]
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_add (f := fun t => TrigPartial a b n t * w t) (g := fun t => c t + s t) (((p653_l26 a b n).mul hw).intervalIntegrable _ _)
        ((hc.add hs).intervalIntegrable _ _), ih,
      intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
      Finset.sum_range_succ, add_assoc]
    unfold c s
    rw [intervalIntegral.integral_const_mul (a (n + 1)),
      intervalIntegral.integral_const_mul (b (n + 1))]

abbrev TrigonometricPartialSumsIntegrateAgainstContinuousWeights := p653_l33

private theorem positiveProjection (a : ℕ → ℝ) {j n : ℕ} (hj : 0 < j) (hn : j ≤ n) :
    (∑ k ∈ Finset.range n, a (k + 1) * (if k + 1 = j then π else 0)) = a j * π := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hm : m ∈ Finset.range n := Finset.mem_range.mpr hn
  have he (k : ℕ) : k + 1 = m + 1 ↔ k = m := by omega
  simp only [he, mul_ite, mul_zero, Finset.sum_ite_eq', if_pos hm]

theorem p653_l35 (a b : ℕ → ℝ) {j n : ℕ} (hj : 0 < j) (hn : j ≤ n) :
    (∫ t in -π..π, TrigPartial a b n t * cos (j * t)) =
      (∫ t in -π..π, a j * cos (j * t) ^ 2) ∧
    (∫ t in -π..π, a j * cos (j * t) ^ 2) = a j * π := by
  have hzero : (∫ t in -π..π, cos (j * t)) = 0 := by
    simpa only [Int.cast_natCast, if_neg (show (j : ℤ) ≠ 0 by omega)] using cosineMean j
  have hsq : (∫ t in -π..π, a j * cos (j * t) ^ 2) = a j * π := by
    rw [intervalIntegral.integral_const_mul]
    have h := (diagonalModes (show (j : ℤ) ≠ 0 by omega)).2
    rw [Int.cast_natCast] at h
    rw [h]
  refine ⟨?_, hsq⟩
  rw [hsq, p653_l33 a b n (fun t => cos (j * t)) (by fun_prop), hzero]
  simp only [fun k => (positiveModeProducts k j).1, mixedNatRev, mul_zero, add_zero, zero_add]
  exact positiveProjection a hj hn

abbrev CosineMomentReducesToTheMatchingSquare := @p653_l35

theorem p653_l55 (a b : ℕ → ℝ) (n : ℕ) :
    (∫ t in -π..π, TrigPartial a b n t) = a 0 * π ∧
    ∀ j : ℕ, 0 < j → j ≤ n →
      (∫ t in -π..π, TrigPartial a b n t * sin (j * t)) = b j * π := by
  constructor
  · have hc (k : ℕ) := (positiveModeProducts k 0).1
    have hs (k : ℕ) := mixedNatRev (k + 1) 0
    simp only [Nat.cast_zero, zero_mul, cos_zero, mul_one, Nat.add_one_ne_zero, if_false] at hc hs
    have h := p653_l33 a b n (fun _ => 1) continuous_const
    simp only [mul_one, hc, hs, mul_zero, add_zero, Finset.sum_const_zero,
      intervalIntegral.integral_const, smul_eq_mul] at h
    rw [h]
    ring
  · intro j hj hn
    have hzero : (∫ t in -π..π, sin (j * t)) = 0 := by simpa using mixedNat 0 j
    rw [p653_l33 a b n (fun t => sin (j * t)) (by fun_prop), hzero]
    simp only [fun k => (positiveModeProducts k j).2, mixedNat, mul_zero, zero_add]
    exact positiveProjection b hj hn

abbrev ConstantAndSineMomentsOfTrigonometricPartialSums := p653_l55

variable {a b : ℕ → ℝ} {f : ℝ → ℝ}

private theorem uniformWeighted
    (hu : TendstoUniformlyOn (TrigPartial a b) f atTop (Icc (-π) π))
    (w : ℝ → ℝ) (hw : ∀ t, |w t| ≤ 1) :
    TendstoUniformlyOn (fun n t => TrigPartial a b n t * w t)
      (fun t => f t * w t) atTop (Icc (-π) π) := by
  refine (Chapter09.definition_9_9_iff ..).mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := (Chapter09.definition_9_9_iff ..).mp hu ε hε
  refine ⟨N, fun n hn t ht => ?_⟩
  rw [← sub_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hw t)).trans_lt (hN n hn t ht)

theorem p653_l45 (hu : TendstoUniformlyOn (TrigPartial a b) f atTop (Icc (-π) π)) (j : ℕ) :
    TendstoUniformlyOn (fun n t => TrigPartial a b n t * cos (j * t))
      (fun t => f t * cos (j * t)) atTop (Icc (-π) π) ∧
    TendstoUniformlyOn (fun n t => TrigPartial a b n t * sin (j * t))
      (fun t => f t * sin (j * t)) atTop (Icc (-π) π) :=
  ⟨uniformWeighted hu _ (fun _ => abs_cos_le_one _),
    uniformWeighted hu _ (fun _ => abs_sin_le_one _)⟩

abbrev UniformTrigonometricLimitSurvivesMultiplicationByModes := @p653_l45

theorem p653_l47 (hu : TendstoUniformlyOn (TrigPartial a b) f atTop (Icc (-π) π)) (j : ℕ) :
    Tendsto (fun n => ∫ t in -π..π, TrigPartial a b n t * cos (j * t))
      atTop (𝓝 (∫ t in -π..π, f t * cos (j * t))) ∧
    Tendsto (fun n => ∫ t in -π..π, TrigPartial a b n t * sin (j * t))
      atTop (𝓝 (∫ t in -π..π, f t * sin (j * t))) := by
  have hc : Continuous (fun t : ℝ => (j : ℝ) * t) := continuous_const.mul continuous_id
  obtain ⟨hcos, hsin⟩ := p653_l45 hu j
  exact ⟨(Chapter09.theorem_9_26 (neg_lt_self pi_pos)
      (fun n => ((p653_l26 a b n).mul (Real.continuous_cos.comp hc)).continuousOn) hcos).2,
    (Chapter09.theorem_9_26 (neg_lt_self pi_pos)
      (fun n => ((p653_l26 a b n).mul (Real.continuous_sin.comp hc)).continuousOn) hsin).2⟩

abbrev UniformTrigonometricLimitCommutesWithModeIntegrals := @p653_l47

theorem theorem_10_34 (hu : TendstoUniformlyOn (TrigPartial a b) f atTop (Icc (-π) π)) :
    ContinuousOn f (Icc (-π) π) ∧ (∀ j, a j = CosineCoeff f j) ∧
      ∀ j, 0 < j → b j = SineCoeff f j := by
  have h := Chapter09.theorem_9_26 (neg_lt_self pi_pos)
    (fun n => (p653_l26 a b n).continuousOn) hu
  have recover {u : ℕ → ℝ} {v c : ℝ} (hl : Tendsto u atTop (𝓝 v))
      (he : ∀ᶠ n in atTop, u n = c * π) : c = 1 / π * v := by
    have hv : v = c * π :=
      tendsto_nhds_unique (hl.congr' (f₂ := fun _ => c * π) he) tendsto_const_nhds
    rw [hv, mul_comm c, one_div, inv_mul_cancel_left₀ pi_ne_zero]
  refine ⟨h.1, fun j => ?_, fun j hj => ?_⟩
  · by_cases hj : j = 0
    · subst j
      simp only [CosineCoeff, p652_l20, Nat.cast_zero, zero_mul, cos_zero, mul_one]
      exact recover h.2 (Eventually.of_forall fun n => (p653_l55 a b n).1)
    · apply recover (p653_l47 hu j).1
      filter_upwards [eventually_ge_atTop j] with n hn
      obtain ⟨h₁, h₂⟩ := p653_l35 a b (Nat.pos_of_ne_zero hj) hn
      exact h₁.trans h₂
  · apply recover (p653_l47 hu j).2
    filter_upwards [eventually_ge_atTop j] with n hn
    exact (p653_l55 a b n).2 j hj hn

abbrev UniformTrigonometricSeriesDeterminesFourierCoefficients := @theorem_10_34

end Bruckner.ElementaryRealAnalysis.Chapter10
