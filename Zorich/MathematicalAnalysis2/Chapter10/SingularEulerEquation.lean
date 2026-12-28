import Zorich.MathematicalAnalysis2.Chapter10.DescentVariations

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {b A B : ℝ} {f : differentiableCurves 0 b}

-- PDF 112:43–46, Problem 5(a). Repeat the derivation of (10.79)
-- and (10.80). Only the integrated formula includes the singular
-- point. The differential equation holds at every positive depth.
theorem exercise_10_6_5_a (ordered : 0 < b)
    (regular : twiceContinuouslyDifferentiableCurve f)
    (fixed : f ∈ fixedEndpointCurves ordered.le A B) :
    ∃ d : definition_10_3_1 univ (formula_10_71 0 b descentLagrangian) f ℝ,
      (∀ h ∈ (fixedEndpointCurves ordered.le A B).direction, (differentialAt d).val h =
        ∫ x in (0 : ℝ)..b, (lagrangianPartial descentLagrangian (trajectory f x) 1 -
          derivWithin (weightedSlope f) (Icc 0 b) x) * curveIntegrand h.val.1 x) ∧
      (affineExtremum (formula_10_71 0 b descentLagrangian) (fixedEndpointCurves ordered.le A B) f →
        ∀ x ∈ Ioc 0 b, lagrangianPartial descentLagrangian (trajectory f x) 1 -
          derivWithin (weightedSlope f) (Icc 0 b) x = 0) := by
  obtain ⟨d, variation⟩ := weightedFirstVariation ordered f
  obtain ⟨r, continuous, rate⟩ := weightedSlopeDerivative regular
  have byParts (h : differentiableCurves 0 b) (left : curveIntegrand h.val.1 0 = 0)
      (right : curveIntegrand h.val.1 b = 0) :
      (differentialAt d).val h =
        ∫ x in (0 : ℝ)..b, (lagrangianPartial descentLagrangian (trajectory f x) 1 -
          slopeRate r x) * curveIntegrand h.val.1 x :=
    (variation h).trans (descentVariationByParts ordered continuous rate h left right)
  have agrees (x : ℝ) (inside : x ∈ Ioc 0 b) :
      derivWithin (weightedSlope f) (Icc 0 b) x = slopeRate r x :=
    (rate x inside).derivWithin (uniqueDiffOn_Icc ordered x ⟨inside.1.le, inside.2⟩)
  refine ⟨d, ?_, ?_⟩
  · intro h tangent
    obtain ⟨left, right⟩ := (p108_l12 fixed h).mp tangent
    rw [byParts h left right]
    apply intervalIntegral.integral_congr
    intro x inside
    rw [uIcc_of_le ordered.le] at inside
    rcases inside.1.eq_or_lt with zero | positive
    · simp only [← zero, left, mul_zero]
    simp only [agrees x ⟨positive, inside.2⟩]
  intro extremum x inside
  rw [(descentPartials _).1, agrees x inside, zero_sub, neg_eq_zero]
  refine vanishingSlopeRate ordered continuous ?_ x inside
  intro h left right
  have zero := stationaryOnAffineSubspace fixed extremum d h ((p108_l12 fixed h).mpr ⟨left, right⟩)
  simpa only [byParts h left right, (descentPartials _).1, zero_sub, neg_mul,
    intervalIntegral.integral_neg, neg_eq_zero] using zero

abbrev SingularDescentEulerEquation := @exercise_10_6_5_a

end
end Zorich.MathematicalAnalysis2.Chapter10
