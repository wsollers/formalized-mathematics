import Zorich.MathematicalAnalysis2.Chapter10.CenteredVariationDerivative

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {a b A B : ℝ} {L : LagrangianPoint → ℝ}

-- This part of the argument uses only stationarity against C²
-- variations. Problem 4 also needs it for a C¹ meridian.
theorem eulerLagrangeOfStationaryTests (ordered : a < b)
    (smooth : definition_10_4_1 ℝ univ L) {f : differentiableCurves a b}
    (stationaryTests : ∀ h : differentiableCurves a b, twiceContinuouslyDifferentiableCurve h →
      curveIntegrand h.val.1 a = 0 → curveIntegrand h.val.1 b = 0 →
      (∫ x in a..b, lagrangianPartial L (trajectory f x) 1 * curveIntegrand h.val.1 x +
        lagrangianPartial L (trajectory f x) 2 * curveIntegrand h.val.2 x) = 0) :
    ∀ x ∈ Icc a b,
      HasDerivWithinAt (velocityPartial L ∘ trajectory f)
        (lagrangianPartial L (trajectory f x) 1) (Icc a b) x ∧
      lagrangianPartial L (trajectory f x) 1 -
        derivWithin (velocityPartial L ∘ trajectory f) (Icc a b) x = 0 := by
  let P := fun x => lagrangianPartial L (trajectory f x) 1
  let Q := velocityPartial L ∘ trajectory f
  have position : ContinuousOn P (Icc a b) :=
    (lagrangianPartial_continuous smooth 1).comp_continuousOn (trajectoryContinuous f)
  have velocity : ContinuousOn Q (Icc a b) :=
    (lagrangianPartial_continuous smooth 2).comp_continuousOn (trajectoryContinuous f)
  -- The construction in part (a) gives a primitive R of P,
  -- continuous even at the endpoints.
  obtain ⟨_, R, _, _, _, continuous, rate⟩ := endpointTestFunction ordered position
  have integrable {g : ℝ → ℝ} (regular : ContinuousOn g (Icc a b)) :
      IntervalIntegrable g volume a b :=
    (regular.mono (uIcc_of_le ordered.le).subset).intervalIntegrable
  have tests (h : differentiableCurves a b) (regular : twiceContinuouslyDifferentiableCurve h)
      (left : curveIntegrand h.val.1 a = 0) (right : curveIntegrand h.val.1 b = 0) :
      (∫ x in a..b, (Q x - R x) * curveIntegrand h.val.2 x) = 0 := by
    have stationary := stationaryTests h regular left right
    have slope (x : ℝ) (member : x ∈ Icc a b) :
        HasDerivWithinAt (curveIntegrand h.val.1) (curveIntegrand h.val.2 x) (Icc a b) x := by
      rw [curveIntegrandAt _ member]
      exact h.property ⟨x, member⟩
    have values := curveIntegrandContinuous h.val.1
    have slopes := curveIntegrandContinuous h.val.2
    have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (u := R) (v := curveIntegrand h.val.1)
      (by rw [uIcc_of_le ordered.le]; exact fun x hx => (rate x hx).hasDerivWithinAt)
      (by rw [uIcc_of_le ordered.le]; exact slope) (integrable position) (integrable slopes)
    rw [left, right, mul_zero, mul_zero, sub_zero, zero_sub] at parts
    have first : IntervalIntegrable (fun x => P x * curveIntegrand h.val.1 x) volume a b :=
      integrable (position.mul values)
    have second : IntervalIntegrable (fun x => Q x * curveIntegrand h.val.2 x) volume a b :=
      integrable (velocity.mul slopes)
    have last : IntervalIntegrable (fun x => R x * curveIntegrand h.val.2 x) volume a b :=
      integrable (continuous.continuousOn.mul slopes)
    change (∫ x in a..b, P x * curveIntegrand h.val.1 x +
      Q x * curveIntegrand h.val.2 x) = 0 at stationary
    rw [intervalIntegral.integral_add first second] at stationary
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub second last, parts, sub_neg_eq_add, add_comm]
    exact stationary
  obtain ⟨c, constant⟩ := constantAgainstVariationDerivatives ordered
    (q := fun x => Q x - R x) (velocity.sub continuous.continuousOn) tests
  intro x member
  have derivative : HasDerivWithinAt Q (P x) (Icc a b) x := by
    apply ((rate x member).add_const c).hasDerivWithinAt.congr_of_mem _ member
    exact fun y hy => sub_eq_iff_eq_add'.mp (constant y hy)
  exact ⟨derivative, sub_eq_zero.mpr
    (derivative.derivWithin (uniqueDiffOn_Icc ordered x member)).symm⟩

-- PDF 112:35–38. Supplied solution of §10.6.4 Problem 3(b).
-- Keep L of class C¹ as in (10.72). In place of differentiating
-- the continuous velocity partial Q in advance, integrate the
-- position partial P. Integration by parts then tests Q − ∫P.
theorem exercise_10_6_3_b (ordered : a < b)
    (smooth : definition_10_4_1 ℝ univ L) {p : curvePair a b}
    (fixed : p ∈ twiceDifferentiableEndpointCurves ordered.le A B)
    (extremum : affineExtremum (formula_10_71 a b L ∘ Prod.fst)
      (twiceDifferentiableEndpointCurves ordered.le A B) p) :
    ∀ x ∈ Icc a b,
      HasDerivWithinAt (velocityPartial L ∘ trajectory p.1)
        (lagrangianPartial L (trajectory p.1 x) 1) (Icc a b) x ∧
      lagrangianPartial L (trajectory p.1 x) 1 -
        derivWithin (velocityPartial L ∘ trajectory p.1) (Icc a b) x = 0 := by
  exact eulerLagrangeOfStationaryTests ordered smooth
    (stationaryTwiceDifferentiableVariation ordered.le smooth fixed extremum)

abbrev EulerLagrangeForTwiceDifferentiableCompetitors := @exercise_10_6_3_b

-- An extremum among C² competitors in the inherited C¹ norm
-- also gives one in the C² norm, by continuity of projection.
theorem eulerLagrangeForRestrictedClass (ordered : a < b)
    (smooth : definition_10_4_1 ℝ univ L) {f : differentiableCurves a b}
    (regular : twiceContinuouslyDifferentiableCurve f)
    (fixed : f ∈ fixedEndpointCurves ordered.le A B)
    (extremum : IsLocalExtrOn (formula_10_71 a b L)
      {g | g ∈ fixedEndpointCurves ordered.le A B ∧ twiceContinuouslyDifferentiableCurve g} f) :
    ∀ x ∈ Icc a b, lagrangianPartial L (trajectory f x) 1 -
      derivWithin (velocityPartial L ∘ trajectory f) (Icc a b) x = 0 := by
  obtain ⟨v, velocity⟩ := regular
  have pair : (f,v) ∈ twiceDifferentiableEndpointCurves ordered.le A B := ⟨fixed, velocity⟩
  have admissible : (twiceDifferentiableEndpointCurves ordered.le A B : Set (curvePair a b)) ⊆
      Prod.fst ⁻¹' {g | g ∈ fixedEndpointCurves ordered.le A B ∧
        twiceContinuouslyDifferentiableCurve g} := fun p hp => ⟨hp.1, p.2, hp.2⟩
  have localPair : IsLocalExtrOn (formula_10_71 a b L)
      {g | g ∈ fixedEndpointCurves ordered.le A B ∧ twiceContinuouslyDifferentiableCurve g}
      (Prod.fst (f,v)) := extremum
  have result := exercise_10_6_3_b ordered smooth pair
    (localPair.comp_continuousOn Prod.fst admissible continuous_fst.continuousOn pair)
  exact fun x hx => (result x hx).2

end
end Zorich.MathematicalAnalysis2.Chapter10
