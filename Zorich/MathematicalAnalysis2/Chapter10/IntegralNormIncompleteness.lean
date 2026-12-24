import Zorich.MathematicalAnalysis2.Chapter10.FunctionNorms
import Zorich.MathematicalAnalysis2.Chapter09.IntegralIncompleteness

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology MeasureTheory
open Zorich.MathematicalAnalysis2.Chapter09
open Zorich.MathematicalAnalysis1.Chapter06

variable {a b c p : ℝ} {K : Type} [RCLike K]

namespace IntegralNorm

-- Use the ramps from §9.5 also for complex-valued functions.
def ramp (K : Type) [RCLike K] (a b c : ℝ) (n : ℕ) : ScalarCurve K a b :=
  ⟨fun x => (Ramp.sequence a b c n x : K),
    RCLike.continuous_ofReal.comp (Ramp.sequence a b c n).continuous⟩

private theorem rampDifference (m n : ℕ) {t : ℝ} (inside : t ∈ Icc a b) :
    |onSegment (Ramp.sequence a b c m) t - onSegment (Ramp.sequence a b c n) t| ≤ 2 := by
  have bounds (k : ℕ) :
      onSegment (Ramp.sequence a b c k) t ∈ Icc (-1 : ℝ) 1 := by
    rw [Ramp.value k inside]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  obtain ⟨low, high⟩ := bounds m
  obtain ⟨low', high'⟩ := bounds n
  exact abs_le.mpr ⟨by linarith, by linarith⟩

-- The same sequence is Cauchy for each finite p because its
-- differences have absolute value at most two.
private theorem rampCauchy (K : Type) [RCLike K] (ac : a < c) (cb : c < b) (hp : 1 ≤ p) :
    ∀ ε > 0, ∃ N, ∀ m > N, ∀ n > N,
      formula_10_12 p (ramp K a b c m - ramp K a b c n) < ε := by
  have ab := ac.trans cb
  have positive := zero_lt_one.trans_le hp
  intro ε pos
  obtain ⟨N, small⟩ := Ramp.p040_l15 ac cb (ε^p / 2^(p-1)) (by positivity)
  refine ⟨N, fun m late n later => ?_⟩
  have estimate := (lt_div_iff₀' (by positivity)).mp (small m late n later)
  unfold formula_10_12 powerMean
  rw [one_div]
  apply (Real.rpow_inv_lt_iff_of_pos (intervalIntegral.integral_nonneg ab.le
    fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) pos.le positive).mpr
  refine lt_of_le_of_lt ?_ estimate
  unfold p039_l50
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on ab.le
    (((onSegment_continuous _).abs.rpow_const fun _ _ =>
      Or.inr positive.le).intervalIntegrable_of_Icc ab.le)
    ((continuousOn_const.mul ((onSegment_continuous _).sub
      (onSegment_continuous _)).abs).intervalIntegrable_of_Icc ab.le)
  intro t inside
  have same : |onSegment (magnitudes (ramp K a b c m - ramp K a b c n)) t| =
      |onSegment (Ramp.sequence a b c m) t - onSegment (Ramp.sequence a b c n) t| := by
    rw [magnitudeValue _ _ inside, abs_of_nonneg (norm_nonneg _), ContinuousMap.sub_apply]
    change ‖(Ramp.sequence a b c m ⟨t,inside⟩ : K) - (Ramp.sequence a b c n ⟨t,inside⟩ : K)‖ = _
    rw [← RCLike.ofReal_sub, RCLike.norm_ofReal,
      ← onSegment_value _ ⟨t,inside⟩, ← onSegment_value (Ramp.sequence a b c n) ⟨t,inside⟩]
  simp only [same, Pi.mul_apply, Pi.sub_apply]
  generalize value : |onSegment (Ramp.sequence a b c m) t -
    onSegment (Ramp.sequence a b c n) t| = d
  have nonnegative : 0 ≤ d := value ▸ abs_nonneg _
  have bounded : d ≤ 2 := value ▸ rampDifference m n inside
  calc
    d ^ p = d ^ (p-1) * d := by
      conv => rhs; rhs; rw [← Real.rpow_one d]
      rw [← Real.rpow_add_of_nonneg nonnegative (sub_nonneg.mpr hp) zero_le_one, sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow nonnegative bounded (sub_nonneg.mpr hp)) nonnegative

-- Conversely, convergence in the integral p-norm implies convergence
-- in the integral 1-norm by Hölder with the constant function one.
private theorem integralBound (K : Type) [RCLike K] (ab : a < b) (hp : 1 ≤ p) :
    ∃ C : ℝ, ∀ g : ScalarCurve K a b, (∫ t in a..b, onSegment (magnitudes g) t) ≤
      formula_10_12 p g * C := by
  rcases hp.eq_or_lt with rfl | strict
  · refine ⟨1, fun g => ?_⟩
    simp only [formula_10_12, powerMean, one_div, inv_one, Real.rpow_one, mul_one]
    exact intervalIntegral.integral_mono_on ab.le
      ((onSegment_continuous _).intervalIntegrable_of_Icc ab.le)
      ((onSegment_continuous _).abs.intervalIntegrable_of_Icc ab.le) fun _ _ => le_abs_self _
  refine ⟨powerMean (fun _ => 1) (Real.conjExponent p) a b, fun g => ?_⟩
  have comparison := exercise_6_2_4_b
    (corollary_6_1_1 ab (onSegment_continuous (magnitudes g)))
    (corollary_6_1_1 ab (continuousOn_const (c := (1 : ℝ))))
    (Real.HolderConjugate.conjExponent strict)
  simp only [mul_one] at comparison
  exact (le_abs_self _).trans comparison

end IntegralNorm

open IntegralNorm

-- PDF 61:50–51. A limit would have continuous real part, which
-- cannot be the integral limit of the original sequence in §9.5.
theorem p061_l50 (K : Type) [RCLike K] (ab : a < b) (hp : 1 ≤ p) :
    ¬ definition_10_1_4 (example_10_1_9 K ab hp) := by
  intro complete
  obtain ⟨c, ac, cb⟩ := exists_between ab
  obtain ⟨f, limit⟩ := (banachCriterion _).mp complete (ramp K a b c) (rampCauchy K ac cb hp)
  let v : SegmentFunction a b := ⟨fun x => RCLike.re (f x), RCLike.continuous_re.comp f.continuous⟩
  obtain ⟨C, upper⟩ := integralBound K ab hp
  apply Ramp.p040_l21 ac cb v
  refine squeeze_zero (fun n => intervalIntegral.integral_nonneg ab.le fun _ _ =>
    abs_nonneg _) (fun n => le_trans ?_ (upper (f - ramp K a b c n))) ?_
  · apply intervalIntegral.integral_mono_on ab.le
      (((onSegment_continuous _).sub (onSegment_continuous _)).abs.intervalIntegrable_of_Icc ab.le)
      ((onSegment_continuous _).intervalIntegrable_of_Icc ab.le)
    intro t inside
    rw [Pi.sub_apply, magnitudeValue _ _ inside, ContinuousMap.sub_apply,
      onSegment_value (Ramp.sequence a b c n) ⟨t,inside⟩, onSegment_value v ⟨t,inside⟩,
      abs_sub_comm]
    refine le_trans ?_ (RCLike.abs_re_le_norm _)
    rw [map_sub]
    simp [ramp, v]
  · simpa only [zero_mul] using limit.mul_const C

abbrev IncompleteIntegralFunctionNorm := @p061_l50

end
end Zorich.MathematicalAnalysis2.Chapter10
