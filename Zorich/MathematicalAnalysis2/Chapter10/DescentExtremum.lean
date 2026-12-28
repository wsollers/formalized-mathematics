import Zorich.MathematicalAnalysis2.Chapter10.DescentTestDerivative

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory Filter Topology

variable {b A B : ℝ} {f : differentiableCurves 0 b}

-- PDF 112:43–46. At an extremum the first variation vanishes.
-- Subtracting c times the integral of h′ changes nothing, and
-- our chosen h′ leaves the integral of a continuous square.
theorem descentStationarity (ordered : 0 < b)
    (fixed : f ∈ fixedEndpointCurves ordered.le A B)
    (extremum : affineExtremum (formula_10_71 0 b descentLagrangian)
      (fixedEndpointCurves ordered.le A B) f) :
    ∃ c : ℝ, ∀ x ∈ Ioc 0 b, weightedSlope f x = c := by
  obtain ⟨d, variation⟩ := weightedFirstVariation ordered f
  obtain ⟨c, h, left, right, shape⟩ :=
    centeredVariation ordered (slopeCoefficientContinuous f)
  have zero := stationaryOnAffineSubspace fixed extremum d h ((p108_l12 fixed h).mpr ⟨left, right⟩)
  rw [variation] at zero
  have derivative (x : ℝ) (inside : x ∈ Icc 0 b) :
      HasDerivWithinAt (curveIntegrand h.val.1) (curveIntegrand h.val.2 x) (Icc 0 b) x := by
    rw [curveIntegrandAt _ inside]
    exact h.property ⟨x, inside⟩
  have integrable : IntervalIntegrable (curveIntegrand h.val.2) volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ordered.le]
    exact curveIntegrandContinuous _
  have mean := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ordered.le
    (curveIntegrandContinuous h.val.1)
    (fun x inside => (derivative x (Ioo_subset_Icc_self inside)).hasDerivAt
      (Icc_mem_nhds inside.1 inside.2)) integrable
  rw [left, right, sub_zero] at mean
  have weighted : IntervalIntegrable
      (fun x => weightedSlope f x * curveIntegrand h.val.2 x) volume 0 b := by
    apply (weightedIntegrable ordered
      ((slopeCoefficientContinuous f).mul (curveIntegrandContinuous h.val.2))).congr_uIoo
    intro x _
    simp only [weightedSlope_eq, mul_assoc, Pi.mul_apply]
  let g := fun x => slopeCoefficient f x - c * Real.sqrt x
  have regular : ContinuousOn g (Icc 0 b) :=
    (slopeCoefficientContinuous f).sub (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
  have square : (∫ x in (0 : ℝ)..b, g x * g x) = 0 := by
    calc
      _ = ∫ x in (0 : ℝ)..b,
          weightedSlope f x * curveIntegrand h.val.2 x - c * curveIntegrand h.val.2 x := by
        apply intervalIntegral.integral_congr_Ioo_of_le ordered.le
        intro x inside
        have positive := Real.sqrt_pos.mpr inside.1
        simp only [shape x (Ioo_subset_Icc_self inside), weightedSlope_eq, depthWeight, g]
        field_simp
      _ = 0 := by
        rw [intervalIntegral.integral_sub weighted (integrable.const_mul c), zero,
          intervalIntegral.integral_const_mul, mean, mul_zero, sub_zero]
  refine ⟨c, fun x inside => ?_⟩
  have vanishes : g x = 0 := by
    by_contra nonzero
    have positive := intervalIntegral.integral_pos (f := fun t => g t * g t) ordered
      (regular.mul regular) (fun t _ => mul_self_nonneg (g t))
      ⟨x, ⟨inside.1.le, inside.2⟩, mul_self_pos.mpr nonzero⟩
    exact positive.ne' square
  rw [weightedSlope_eq, depthWeight, sub_eq_zero.mp vanishes]
  field_simp [(Real.sqrt_pos.mpr inside.1).ne']

-- Thus even for a C¹ extremal we obtain the classical equation
-- at each nonsingular depth, including the one-sided endpoint.
theorem descentEulerAtExtremum (ordered : 0 < b)
    (fixed : f ∈ fixedEndpointCurves ordered.le A B)
    (extremum : affineExtremum (formula_10_71 0 b descentLagrangian)
      (fixedEndpointCurves ordered.le A B) f) :
    ∀ x ∈ Ioc 0 b, HasDerivWithinAt (weightedSlope f) 0 (Icc 0 b) x := by
  obtain ⟨c, constant⟩ := descentStationarity ordered fixed extremum
  intro x inside
  apply (hasDerivWithinAt_const x (Icc 0 b) c).congr_of_eventuallyEq _ (constant x inside)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds inside.1)] with y segment positive
  exact constant y ⟨positive, segment.2⟩

end
end Zorich.MathematicalAnalysis2.Chapter10
