import Zorich.MathematicalAnalysis2.Chapter10.DescentEulerEquation

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {x₁ g A B : ℝ} {f : differentiableCurves 0 x₁}

-- PDF 110:15–18. Integrate the zero derivative from a positive
-- depth x to the endpoint x₁. The singular endpoint zero does
-- not enter this step.
theorem descentRatioConstant
    (equation : ∀ t ∈ Ioc 0 x₁, HasDerivWithinAt (descentRatio f) 0 (Icc 0 x₁) t)
    {x : ℝ} (inside : x ∈ Ioc 0 x₁) :
    descentRatio f x = descentRatio f x₁ := by
  have continuous : ContinuousOn (descentRatio f) (Icc x x₁) := by
    intro t member
    have derivative := equation t ⟨inside.1.trans_le member.1, member.2⟩
    exact derivative.continuousWithinAt.mono (Icc_subset_Icc_left inside.1.le)
  have derivative (t : ℝ) (member : t ∈ Ioo x x₁) : HasDerivAt (descentRatio f) 0 t := by
    have positive := inside.1.trans member.1
    exact (equation t ⟨positive, member.2.le⟩).hasDerivAt (Icc_mem_nhds positive member.2)
  have difference := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun _ => (0 : ℝ)) inside.2 continuous derivative intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at difference
  exact (sub_eq_zero.mp difference.symm).symm

-- Multiply by √x before extending to x = 0. Both sides of the
-- resulting equation are continuous on the whole segment.
theorem descentSlopeIdentity (down : 0 < x₁)
    (equation : ∀ t ∈ Ioc 0 x₁, HasDerivWithinAt (descentRatio f) 0 (Icc 0 x₁) t) :
    ∀ x ∈ Icc 0 x₁, graphSpeedSlope (curveIntegrand f.val.2 x) =
      descentRatio f x₁ * Real.sqrt x := by
  have positiveDepth : EqOn (slopeCoefficient f)
      (fun x => descentRatio f x₁ * Real.sqrt x) (Ioc 0 x₁) := by
    intro x inside
    have positive := Real.sqrt_pos.mpr inside.1
    rw [← descentRatioConstant equation inside, ← weightedSlope_eq_descentRatio,
      weightedSlope_eq, depthWeight]
    field_simp
  have closed := positiveDepth.of_subset_closure (slopeCoefficientContinuous f)
    (continuousOn_const.mul Real.continuous_sqrt.continuousOn) Ioc_subset_Icc_self
    (by rw [closure_Ioc down.ne])
  intro x inside
  exact (graphLengthPartials (trajectory f x)).2.symm.trans (closed inside)

-- PDF 110:19–20. A zero integration constant forces the
-- horizontal derivative to vanish and hence both endpoints to
-- lie on the same vertical line.
theorem descentConstantNonzero (down : 0 < x₁) (separate : A ≠ B)
    (fixed : f ∈ fixedEndpointCurves down.le A B) {c : ℝ}
    (identity : ∀ x ∈ Icc 0 x₁, graphSpeedSlope (curveIntegrand f.val.2 x) =
      c * Real.sqrt x) : c ≠ 0 := by
  intro zero
  have derivative (t : ℝ) (inside : t ∈ Ioo 0 x₁) : HasDerivAt (curveIntegrand f.val.1) 0 t := by
    have member := Ioo_subset_Icc_self inside
    have value := identity t member
    rw [graphSpeedSlope, zero, zero_mul, div_eq_zero_iff] at value
    have flat := value.resolve_right (graphSpeed_positive _).ne'
    rw [curveIntegrandAt _ member] at flat
    have slope := (f.property ⟨t, member⟩).hasDerivAt (Icc_mem_nhds inside.1 inside.2)
    rwa [flat] at slope
  have difference := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun _ => (0 : ℝ)) down.le (curveIntegrandContinuous f.val.1)
    derivative intervalIntegrable_const
  rw [intervalIntegral.integral_zero, curveIntegrandAt _ (right_mem_Icc.mpr down.le),
    curveIntegrandAt _ (left_mem_Icc.mpr down.le), fixed.1, fixed.2] at difference
  exact separate (sub_eq_zero.mp difference.symm).symm

theorem formula_10_86 (gravity : 0 < g) (down : 0 < x₁) (separate : A ≠ B)
    (fixed : f ∈ fixedEndpointCurves down.le A B)
    (extremum : affineExtremum (travelTime g) (fixedEndpointCurves down.le A B) f) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x ∈ Icc 0 x₁,
      curveIntegrand f.val.2 x / Real.sqrt (1 + curveIntegrand f.val.2 x ^ 2) =
        c * Real.sqrt x := by
  have identity := descentSlopeIdentity down (p110_l10 gravity down fixed extremum)
  exact ⟨descentRatio f x₁, descentConstantNonzero down separate fixed identity, identity⟩

abbrev DescentFirstIntegralWithNonzeroConstant := @formula_10_86

end
end Zorich.MathematicalAnalysis2.Chapter10
