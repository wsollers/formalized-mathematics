import Zorich.MathematicalAnalysis2.Chapter10.MovingDescentTime
import Zorich.MathematicalAnalysis2.Chapter10.DescentFirstIntegral
import Zorich.MathematicalAnalysis2.Chapter10.CenteredVariationDerivative

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {g u b A B : ℝ}

-- PDF 112:47–49. The same factorization as in part (a) is
-- simpler now. The continuous weight acts by multiplication on
-- C[0,b], followed by the integration operator of (10.75).
private def timeFactor (gravity : 0 < g) (moving : 0 < u) (ordered : 0 < b) :
    continuousLinearSubspace ℝ (ScalarCurve ℝ 0 b) ℝ := by
  let W : ScalarCurve ℝ 0 b :=
    ⟨_, continuousOn_iff_continuous_restrict.mp (movingWeightContinuous gravity moving b)⟩
  let multiply : ScalarCurve ℝ 0 b →ₗ[ℝ] ScalarCurve ℝ 0 b :=
    { toFun := fun F => W * F
      map_add' := fun _ _ => mul_add _ _ _
      map_smul' := fun _ _ => mul_smul_comm _ _ _ }
  have continuous : Continuous multiply := continuous_const.mul continuous_id
  exact ⟨(integralFactor ordered.le).val.comp multiply,
    (show Continuous (integralFactor ordered.le).val from (integralFactor ordered.le).property).comp
      continuous⟩

theorem movingFirstVariation (gravity : 0 < g) (moving : 0 < u) (ordered : 0 < b)
    (f : differentiableCurves 0 b) :
    ∃ d : definition_10_3_1 univ (movingTravelTime g u) f ℝ,
      ∀ h : differentiableCurves 0 b, (differentialAt d).val h =
        ∫ x in (0 : ℝ)..b, movingTimeWeight g u x * slopeCoefficient f x *
          curveIntegrand h.val.2 x := by
  have smooth := (velocityPartialRegular graphLengthRegularity).1
  let W : ScalarCurve ℝ 0 b :=
    ⟨_, continuousOn_iff_continuous_restrict.mp (movingWeightContinuous gravity moving b)⟩
  have factorization : movingTravelTime g u =
      (timeFactor gravity moving ordered).val ∘ formula_10_73 smooth := by
    funext k
    change movingTravelTime g u k =
      ∫ x in (0 : ℝ)..b, curveIntegrand (W * formula_10_73 smooth k) x
    apply intervalIntegral.integral_congr
    intro x inside
    rw [uIcc_of_le ordered.le] at inside
    rw [curveIntegrandAt _ inside, ContinuousMap.mul_apply]
    rfl
  rw [factorization]
  obtain ⟨first, _, evaluate⟩ := formula_10_76_corrected smooth f
  obtain ⟨second, linear⟩ := example_10_3_2 (timeFactor gravity moving ordered)
    (formula_10_73 smooth f)
  obtain ⟨d, derivative⟩ := p080_l10 isOpen_univ isOpen_univ
    (fun _ _ => mem_univ _) (mem_univ f) first second
  refine ⟨d, fun h => ?_⟩
  rw [derivative, linear]
  change (∫ x in (0 : ℝ)..b, curveIntegrand (W * (differentialAt first).val h) x) = _
  apply intervalIntegral.integral_congr
  intro x inside
  rw [uIcc_of_le ordered.le] at inside
  simp only [curveIntegrandAt _ inside, ContinuousMap.mul_apply, evaluate,
    (graphLengthPartials _).1, zero_mul, zero_add, mul_assoc]
  rfl

-- The velocity partial is continuous at the initial point.
-- The centered tests of Problem 3(b) show that it is constant
-- throughout the interval. Its derivative therefore vanishes.
theorem movingEulerEquation (gravity : 0 < g) (moving : 0 < u) (ordered : 0 < b)
    {f : differentiableCurves 0 b} (fixed : f ∈ fixedEndpointCurves ordered.le A B)
    (extremum : affineExtremum (movingTravelTime g u) (fixedEndpointCurves ordered.le A B) f) :
    let ratio := fun x => graphSpeedSlope (curveIntegrand f.val.2 x) /
      Real.sqrt (u ^ 2 + 2 * g * x)
    ∃ k : ℝ, ∀ x ∈ Icc 0 b, ratio x = k ∧ HasDerivWithinAt ratio 0 (Icc 0 b) x := by
  intro ratio
  obtain ⟨d, variation⟩ := movingFirstVariation gravity moving ordered f
  have regular := (movingWeightContinuous gravity moving b).mul (slopeCoefficientContinuous f)
  obtain ⟨k, constant⟩ := constantAgainstVariationDerivatives ordered regular
    (fun h _ left right => (variation h).symm.trans
      (stationaryOnAffineSubspace fixed extremum d h ((p108_l12 fixed h).mpr ⟨left, right⟩)))
  have value (x : ℝ) (member : x ∈ Icc 0 b) : ratio x = k := by
    rw [← constant x member, Pi.mul_apply, slopeCoefficient, Function.comp_apply,
      (graphLengthPartials _).2, movingTimeWeight, mul_comm, ← div_eq_mul_inv]
    rfl
  refine ⟨k, fun x member => ⟨value x member, ?_⟩⟩
  exact (hasDerivWithinAt_const x _ k).congr_of_mem (fun _ hx => value _ hx) member

end
end Zorich.MathematicalAnalysis2.Chapter10
