import OSearcoid.MetricSpaces.Chapter09.Lipschitz
import OSearcoid.MetricSpaces.Chapter07.Ramps
import Mathlib.Analysis.RCLike.Basic

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter09

open Set Filter Metric Bornology Chapter01 Chapter07
open scoped Topology

section Linear
variable {K V W : Type*} [RCLike K] [NormedAddCommGroup V] [NormedAddCommGroup W]
  [NormedSpace K V] [NormedSpace K W] {f : V →ₗ[K] W}

theorem p172_l29 (f : V →ₗ[K] W) (z : V) {r : ℝ} (positive : 0 < r)
    {x : V} (nonzero : x ≠ 0) :
    let scaled := ((r / ‖x‖ : ℝ) : K) • x
    dist (z + scaled) z = r ∧ dist (f (z + scaled)) (f z) = (r / ‖x‖) * ‖f x‖ := by
  have size := norm_pos_iff.mpr nonzero
  simp [dist_eq_norm, norm_smul, abs_of_pos positive, positive.le, div_mul_cancel₀ _ size.ne']
abbrev ScalingADifferenceToAPrescribedRadius := @p172_l29

theorem linearControl (f : V →ₗ[K] W) (z : V) {r C : ℝ} (radius : 0 < r)
    (positive : 0 < C) (bound : ∀ w, dist w z ≤ r → dist (f w) (f z) ≤ C) :
    PositiveLipschitzConstant (C/r) f := by
  refine ⟨div_pos positive radius, fun a b => ?_⟩
  by_cases equal : a = b
  · simp [equal]
  obtain ⟨exactRadius, exactSize⟩ := p172_l29 f z radius (sub_ne_zero.mpr equal)
  have estimate := bound _ exactRadius.le
  rw [exactSize] at estimate
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  have size := norm_pos_iff.mpr (sub_ne_zero.mpr equal)
  rw [div_mul_eq_mul_div, div_le_iff₀ size] at estimate
  rw [div_mul_eq_mul_div, le_div_iff₀ radius, mul_comm]
  exact estimate

theorem example_9_4_7 {z : V} (continuous : ContinuousAt f z) : hasConstant f := by
  obtain ⟨δ, positive, controls⟩ := Metric.continuousAt_iff.mp continuous 1 zero_lt_one
  exact ⟨_, linearControl f z (half_pos positive) zero_lt_one fun _ near =>
    (controls (near.trans_lt (half_lt_self positive))).le⟩
abbrev LinearContinuityAtOnePointGivesGlobalLipschitzControl := @example_9_4_7

theorem p173_l31 (f : V →ₗ[K] W) :
    Continuous f ↔ IsBounded (f '' ball 0 1) := by
  constructor
  · intro continuous
    obtain ⟨_, bound⟩ := example_9_4_7 (continuous.continuousAt (x := 0))
    exact (theorem_9_4_3 bound isBounded_ball).1
  intro bounded
  obtain ⟨C, positive, controls⟩ := bounded.exists_pos_norm_le
  have estimate : PositiveLipschitzConstant (C / (1/2)) f := by
    apply linearControl f 0 (by norm_num) positive
    intro w near
    rw [map_zero, dist_zero_right]
    exact controls _ (mem_image_of_mem f (mem_ball.mpr (near.trans_lt (by norm_num))))
  exact (asLipschitz estimate).continuous
abbrev LinearContinuityIsEquivalentToBoundednessOnTheUnitBall := @p173_l31

-- Divide by the norm of `f x` because of Errata OSearcoid-052.
theorem p304_l05 {x : V} (nonzero : f x ≠ 0) {r : ℝ} (positive : 0 < r) :
    ‖f (((r / ‖f x‖ : ℝ) : K) • x)‖ = r := by
  have size := norm_pos_iff.mpr nonzero
  rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (div_pos positive size),
    div_mul_cancel₀ _ size.ne']
abbrev NonzeroLinearMapsAttainEveryPositiveOutputNorm := @p304_l05

theorem p304_l06_counterexample :
    ∃ f : ℝ →ₗ[ℝ] (ℝ × ℝ), f 1 ≠ 0 ∧ (1, 0) ∉ range f := by
  refine ⟨(0 : ℝ →ₗ[ℝ] ℝ).prod LinearMap.id, by simp, ?_⟩
  rintro ⟨x, image⟩
  have impossible := congrArg Prod.fst image
  exact zero_ne_one (α := ℝ) impossible
abbrev NonzeroLinearMapsNeedNotHitAPrescribedVector := p304_l06_counterexample

theorem exercise_9_11 (bounded : IsBounded (range f)) : f = 0 := by
  obtain ⟨C, positive, controls⟩ := bounded.exists_pos_norm_le
  ext x
  change f x = 0
  by_contra nonzero
  have value := p304_l05 nonzero (show 0 < C+1 by positivity)
  exact (lt_add_one C).not_ge (value.symm.trans_le (controls _ (mem_range_self _)))
abbrev GloballyBoundedLinearMapsVanish := @exercise_9_11

end Linear

def p173_l06 : C(Segment, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ t in (0 : ℝ)..1, f (clamp t)
  map_add' f g := intervalIntegral.integral_add (p129_l03 f).2 (p129_l03 g).2
  map_smul' c f := intervalIntegral.integral_smul c (fun t => f (clamp t))
abbrev SignedAreaFunctional := p173_l06

theorem p173_l18 (curve : C(Segment, ℝ)) : |SignedAreaFunctional curve| ≤ ‖curve‖ := by
  have estimate := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (f := fun t => curve (clamp t))
    (fun t _ => ContinuousMap.norm_coe_le_norm curve (clamp t))
  simpa [Real.norm_eq_abs, SignedAreaFunctional, p173_l06] using estimate
abbrev AbsoluteSignedAreaIsBoundedByTheSupremumNorm := p173_l18

theorem example_9_4_8 : PositiveLipschitzConstant 1 SignedAreaFunctional := by
  refine ⟨zero_lt_one, fun f g => ?_⟩
  rw [one_mul, Real.dist_eq, ← map_sub, dist_eq_norm]
  exact p173_l18 _
abbrev SignedAreaHasUnitLipschitzConstant := example_9_4_8

theorem p173_l19 {curves : ℕ → C(Segment, ℝ)} (limit : Tendsto curves atTop (𝓝 0)) :
    Tendsto (SignedAreaFunctional ∘ curves) atTop (𝓝 0) ∧ ContinuousAt SignedAreaFunctional 0 := by
  have continuous := (asLipschitz example_9_4_8).continuous
  exact ⟨by simpa using (continuous.tendsto 0).comp limit, continuous.continuousAt⟩
abbrev UniformlyVanishingCurvesHaveVanishingSignedAreas := @p173_l19

theorem p173_l28 (r : ℝ) : SignedAreaFunctional (ContinuousMap.const Segment r) = r := by
  change (∫ _ in (0 : ℝ)..1, r) = r
  simp [intervalIntegral.integral_const]
abbrev ConstantCurvesRealizeEverySignedArea := p173_l28

theorem p173_l26 : Continuous SignedAreaFunctional ∧ ¬ BoundedFunction SignedAreaFunctional := by
  refine ⟨(asLipschitz example_9_4_8).continuous, fun bounded => ?_⟩
  obtain ⟨C, upper⟩ := bounded.bddAbove
  exact (lt_add_one C).not_ge (upper ⟨_, p173_l28 _⟩)
abbrev SignedAreaIsNotABoundedContinuousFunctional := p173_l26

theorem p173_l11 {positiveArea negativeArea : ℝ}
    (above : |positiveArea - 0.13542| ≤ 0.000005)
    (below : |negativeArea - 0.19208| ≤ 0.000005) :
    |positiveArea - negativeArea - (-0.05666)| ≤ 0.00001 := by
  rw [abs_le] at above below ⊢
  constructor <;> linarith
abbrev RoundingErrorForTheDifferenceOfTwoLobeAreas := @p173_l11

end OSearcoid.MetricSpaces.Chapter09
