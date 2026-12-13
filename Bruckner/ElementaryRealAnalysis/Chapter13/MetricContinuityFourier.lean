import Bruckner.ElementaryRealAnalysis.Chapter13.MetricContinuityIntegral
import Bruckner.ElementaryRealAnalysis.Chapter13.SequenceSpaces
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Example 13.25, Exercise 13.6.15 and Note 317. Frequencies are positive:
index `k` means frequency `k + 1`. The series is given by its ordered
partial sums, without asserting convergence to the input. Bessel's estimate
comes from the nonnegative integrated square of the projection error. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter08 MeasureTheory Real Set

private def mode13 (k : ℕ) (t : ℝ) := sin (((k + 1 : ℕ) : ℝ) * t)

private theorem modeContinuous (k : ℕ) : Continuous (mode13 k) := by
  unfold mode13
  fun_prop

def p849_l13 (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  2 / π * ∫ t in (0 : ℝ)..π, f t * mode13 k t

abbrev FourierSineCoefficientOnTheHalfPeriod := p849_l13

def p849_l07 (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, p849_l13 f k * mode13 k x

abbrev FourierSinePartialSumOnTheHalfPeriod := p849_l07

theorem p849_l15 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 π)) (k : ℕ) :
    HasRiemannIntegral (fun t => f t * sin (((k + 1 : ℕ) : ℝ) * t))
      0 π (π / 2 * p849_l13 f k) ∧
    HasRiemannIntegral (fun t => f t ^ 2) 0 π (∫ t in (0 : ℝ)..π, f t ^ 2) := by
  have he : π / 2 * p849_l13 f k = ∫ t in (0 : ℝ)..π, f t * mode13 k t := by
    unfold p849_l13
    rw [← mul_assoc, div_mul_div_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      div_self pi_ne_zero, one_mul]
  rw [he]
  exact ⟨continuous_hasRiemannIntegral pi_pos (hf.mul (modeContinuous k).continuousOn),
    continuous_hasRiemannIntegral pi_pos (hf.pow 2)⟩

abbrev TaggedValuesOfFourierCoefficientAndEnergy := @p849_l15

private theorem halfCosineMean (k : ℤ) :
    (∫ t in (0 : ℝ)..π, cos (k * t)) = if k = 0 then π else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [intervalIntegral.integral_const, smul_eq_mul]
  · rw [if_neg hk, intervalIntegral.integral_comp_mul_left cos (Int.cast_ne_zero.mpr hk),
      integral_cos, mul_zero, sin_int_mul_pi, sin_zero, sub_self, smul_zero]

private theorem halfSineProduct (k j : ℤ) (hp : k + j ≠ 0) :
    (∫ t in (0 : ℝ)..π, sin (k * t) * sin (j * t)) = if k = j then π / 2 else 0 := by
  have hc : Continuous (fun t : ℝ => cos (k * t) * cos (j * t)) := by fun_prop
  have hs : Continuous (fun t : ℝ => sin (k * t) * sin (j * t)) := by fun_prop
  have h₁ : (∫ t in (0 : ℝ)..π, cos (k * t) * cos (j * t)) +
      (∫ t in (0 : ℝ)..π, sin (k * t) * sin (j * t)) =
      if k - j = 0 then π else 0 := by
    rw [← intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
      ← halfCosineMean (k - j)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Int.cast_sub, sub_mul, cos_sub]
  have h₂ : (∫ t in (0 : ℝ)..π, cos (k * t) * cos (j * t)) -
      (∫ t in (0 : ℝ)..π, sin (k * t) * sin (j * t)) = 0 := by
    have hz := halfCosineMean (k + j)
    rw [if_neg hp] at hz
    rw [← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _)]
    refine Eq.trans ?_ hz
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Int.cast_add, add_mul, cos_add]
  by_cases he : k = j
  · rw [if_pos he]
    rw [if_pos (sub_eq_zero.mpr he)] at h₁
    linarith
  · rw [if_neg he]
    rw [if_neg (sub_ne_zero.mpr he)] at h₁
    linarith

private theorem modeProduct (k j : ℕ) :
    (∫ t in (0 : ℝ)..π, mode13 k t * mode13 j t) = if k = j then π / 2 else 0 := by
  have he : ((k + 1 : ℕ) : ℤ) = ((j + 1 : ℕ) : ℤ) ↔ k = j := by omega
  simpa only [mode13, Int.cast_natCast, he] using
    halfSineProduct ((k + 1 : ℕ) : ℤ) ((j + 1 : ℕ) : ℤ) (by omega)

private theorem projectionContinuous (f : ℝ → ℝ) (n : ℕ) : Continuous (p849_l07 f n) :=
  continuous_finsetSum (Finset.range n) fun k _ => continuous_const.mul (modeContinuous k)

private theorem projectionIntegral (f : ℝ → ℝ) (n : ℕ) (w : ℝ → ℝ) (hw : Continuous w) :
    (∫ t in (0 : ℝ)..π, w t * p849_l07 f n t) =
      ∑ k ∈ Finset.range n, p849_l13 f k * (∫ t in (0 : ℝ)..π, w t * mode13 k t) := by
  let g := fun k t => p849_l13 f k * (w t * mode13 k t)
  have hi (k : ℕ) (_ : k ∈ Finset.range n) : IntervalIntegrable (g k) volume 0 π :=
    (continuous_const.mul (hw.mul (modeContinuous k))).intervalIntegrable _ _
  calc
    _ = ∫ t in (0 : ℝ)..π, ∑ k ∈ Finset.range n, g k t := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [p849_l07, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum hi]
      exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _

private theorem projectionMode (f : ℝ → ℝ) (n j : ℕ) (hj : j ∈ Finset.range n) :
    (∫ t in (0 : ℝ)..π, p849_l07 f n t * mode13 j t) = π / 2 * p849_l13 f j := by
  calc
    _ = ∫ t in (0 : ℝ)..π, mode13 j t * p849_l07 f n t :=
      intervalIntegral.integral_congr fun _ _ => mul_comm _ _
    _ = _ := by
      rw [projectionIntegral f n _ (modeContinuous j)]
      simp only [modeProduct, mul_ite, mul_zero, Finset.sum_ite_eq, if_pos hj]
      exact mul_comm _ _

private theorem projectionEnergy {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) :
    (∫ t in (0 : ℝ)..π, f t * p849_l07 f n t) =
        π / 2 * (∑ k ∈ Finset.range n, p849_l13 f k ^ 2) ∧
      (∫ t in (0 : ℝ)..π, p849_l07 f n t * p849_l07 f n t) =
        π / 2 * (∑ k ∈ Finset.range n, p849_l13 f k ^ 2) := by
  rw [projectionIntegral f n f hf, projectionIntegral f n _ (projectionContinuous f n),
    Finset.mul_sum]
  constructor
  · refine Finset.sum_congr rfl fun k _ => ?_
    have he : π / 2 * p849_l13 f k = ∫ t in (0 : ℝ)..π, f t * mode13 k t :=
      (theorem_8_17_value (p849_l15 hf.continuousOn k).1).2
    rw [← he]
    ring
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [projectionMode f n k hk]
    ring

theorem p849_l22_finite {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) :
    (∑ k ∈ Finset.range n, p849_l13 f k ^ 2) ≤ 2 / π * ∫ t in (0 : ℝ)..π, f t ^ 2 := by
  let P := p849_l07 f n
  have hP : Continuous P := projectionContinuous f n
  have hi : IntervalIntegrable (fun t => 2 * (f t * P t)) volume 0 π :=
    (continuous_const.mul (hf.mul hP)).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun t => P t * P t) volume 0 π :=
    (hP.mul hP).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on pi_pos.le (hi.sub hj)
    ((hf.pow 2).intervalIntegrable _ _) (fun t _ => by
      change 2 * (f t * P t) - P t * P t ≤ f t ^ 2
      nlinarith [sq_nonneg (f t - P t)])
  change (∫ t in (0 : ℝ)..π, 2 * (f t * P t) - P t * P t) ≤ _ at h
  rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_const_mul] at h
  unfold P at h
  rw [(projectionEnergy hf n).1, (projectionEnergy hf n).2] at h
  simp only [Pi.pow_apply] at h
  rw [div_mul_eq_mul_div₀, le_div_iff₀ pi_pos]
  linarith

abbrev FiniteBesselBoundForPositiveSineModes := @p849_l22_finite

theorem p849_l22 {f : ℝ → ℝ} (hf : Continuous f) :
    Summable (fun k => p849_l13 f k ^ 2) ∧
    (∑' k, p849_l13 f k ^ 2) ≤ 2 / π * ∫ t in (0 : ℝ)..π, f t ^ 2 :=
  ⟨summable_of_sum_range_le (fun _ => sq_nonneg _) (p849_l22_finite hf),
    Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) (p849_l22_finite hf)⟩

abbrev BesselInequalityForTheFourierSineSeries := @p849_l22

def example_13_25 (f : ContinuousIntervalMaps 0 π) : RealSquareSequences :=
  ⟨p849_l13 (IccExtend pi_pos.le f), (p825_l21_iff _).mpr
    (p849_l22 (continuous_IccExtend_iff.mpr f.continuous)).1⟩

abbrev FourierSineOperatorIntoSquareSummableSequences := example_13_25

theorem p849_l32 (f : ContinuousIntervalMaps 0 π) :
    (∀ k, example_13_25 f k = 2 / π *
      ∫ t in (0 : ℝ)..π, IccExtend pi_pos.le f t * sin (((k + 1 : ℕ) : ℝ) * t)) ∧
    (∑' k, example_13_25 f k ^ 2) ≤ 2 / π * ∫ t in (0 : ℝ)..π, IccExtend pi_pos.le f t ^ 2 :=
  ⟨fun _ => rfl, (p849_l22 (continuous_IccExtend_iff.mpr f.continuous)).2⟩

abbrev IntervalFourierCoefficientsAndEnergyBound := p849_l32

theorem note_317 (f g : ContinuousIntervalMaps 0 π) :
    dist (example_13_25 f) (example_13_25 g) ≤ √2 * dist f g := by
  let F := IccExtend pi_pos.le f
  let G := IccExtend pi_pos.le g
  have hf : Continuous F := continuous_IccExtend_iff.mpr f.continuous
  have hg : Continuous G := continuous_IccExtend_iff.mpr g.continuous
  have he (k : ℕ) : example_13_25 f k - example_13_25 g k = p849_l13 (fun t => F t - G t) k := by
    change p849_l13 F k - p849_l13 G k = _
    unfold p849_l13
    simp_rw [sub_mul]
    have h := intervalIntegral.integral_sub (μ := volume) ((hf.mul (modeContinuous k)).intervalIntegrable 0 π)
      ((hg.mul (modeContinuous k)).intervalIntegrable 0 π)
    simp only [Pi.mul_apply] at h
    rw [h, mul_sub]
  have hi : (∫ t in (0 : ℝ)..π, (F t - G t) ^ 2) ≤ π * dist f g ^ 2 := by
    calc
      _ ≤ ∫ _t in (0 : ℝ)..π, dist f g ^ 2 := by
        refine intervalIntegral.integral_mono_on pi_pos.le
          (((hf.sub hg).pow 2).intervalIntegrable _ _) intervalIntegrable_const ?_
        intro t ht
        apply sq_le_sq.mpr
        unfold F G
        rw [IccExtend_of_mem pi_pos.le _ ht, IccExtend_of_mem pi_pos.le _ ht,
          abs_of_nonneg (show 0 ≤ dist f g from dist_nonneg), ← Real.dist_eq]
        exact ContinuousMap.dist_apply_le_dist _
      _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [← p826_l04, SquareSequenceDistance, p825_l26]
  simp_rw [he]
  calc
    _ ≤ √(2 / π * ∫ t in (0 : ℝ)..π, (F t - G t) ^ 2) :=
      Real.sqrt_le_sqrt (p849_l22 (hf.sub hg)).2
    _ ≤ √(2 / π * (π * dist f g ^ 2)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hi (by positivity))
    _ = _ := by
      rw [← mul_assoc, div_mul_cancel₀ _ pi_ne_zero,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq dist_nonneg]

abbrev BesselControlsDistanceOfSineCoefficientSequences := note_317

theorem exercise_13_6_15 : Continuous example_13_25 :=
  (LipschitzWith.of_dist_le' note_317).continuous

abbrev FourierSineOperatorIsSupToSquareContinuous := exercise_13_6_15

end Bruckner.ElementaryRealAnalysis.Chapter13
