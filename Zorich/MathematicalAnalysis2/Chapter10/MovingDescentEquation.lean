import Zorich.MathematicalAnalysis2.Chapter10.MovingDescentVariation
import Zorich.MathematicalAnalysis2.Chapter10.DescentCycloidCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {g u b A B c h : ℝ} {f : differentiableCurves 0 b}

-- PDF 112:47–49. Express the first integral in terms of the
-- distance below the level of zero kinetic energy. This replaces
-- x in (10.86) by x + h, where h = u²/(2g).
theorem movingDescentSlope (gravity : 0 < g) (moving : 0 < u)
    (ordered : 0 < b) (separate : A ≠ B)
    (fixed : f ∈ fixedEndpointCurves ordered.le A B)
    (extremum : affineExtremum (movingTravelTime g u) (fixedEndpointCurves ordered.le A B) f) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x ∈ Icc 0 b,
      graphSpeedSlope (curveIntegrand f.val.2 x) = c * Real.sqrt (x + releaseHeight g u) := by
  obtain ⟨k, constant⟩ := movingEulerEquation gravity moving ordered fixed extremum
  let c := k * Real.sqrt (2 * g)
  have slope (x : ℝ) (member : x ∈ Icc 0 b) :
      graphSpeedSlope (curveIntegrand f.val.2 x) = c * Real.sqrt (x + releaseHeight g u) := by
    have depth := member.1
    have positive : 0 < Real.sqrt (u ^ 2 + 2 * g * x) := by positivity
    have value := (div_eq_iff positive.ne').mp (constant x member).1
    rw [shiftedDepthIdentity gravity, Real.sqrt_mul (by positivity), ← mul_assoc] at value
    exact value
  refine ⟨c, ?_, slope⟩
  intro zero
  apply descentConstantNonzero ordered separate fixed (c := 0) _ rfl
  intro x member
  rw [slope x member, zero, zero_mul, zero_mul]

-- Take the principal tangent angle as in (10.88). Its sine
-- is c√(x+h), with sign retained throughout the calculation.
def movingAngle (c h x : ℝ) := Real.arcsin (c * Real.sqrt (x + h))

theorem movingAngleAt {v x : ℝ} (slope : graphSpeedSlope v = c * Real.sqrt (x + h)) :
    movingAngle c h x = Real.arctan v ∧
      Real.sin (movingAngle c h x) = c * Real.sqrt (x + h) := by
  have sine : Real.sin (Real.arctan v) = c * Real.sqrt (x + h) := (Real.sin_arctan v).trans slope
  have range := Real.arctan_mem_Ioo v
  rw [movingAngle, ← sine, Real.arcsin_sin range.1.le range.2.le]
  exact ⟨rfl, rfl⟩

-- With nonzero initial speed the parameter is regular from
-- the start. Differentiate the primitive from (10.90) with
-- respect to x and recover dy/dx = tan φ.
theorem movingPrimitiveDerivative {v x : ℝ} (scale : c ≠ 0) (positive : 0 < x + h)
    (slope : graphSpeedSlope v = c * Real.sqrt (x + h)) :
    HasDerivAt (descentPrimitive c ∘ movingAngle c h) v x := by
  obtain ⟨angle, sine⟩ := movingAngleAt slope
  have cosine : Real.cos (movingAngle c h x) = 1 / graphSpeed v := by
    rw [angle, Real.cos_arctan]
    rfl
  have root : Real.sqrt (1 - (c * Real.sqrt (x + h)) ^ 2) = 1 / graphSpeed v :=
    (Real.cos_arcsin _).symm.trans cosine
  have interior : 0 < 1 - (c * Real.sqrt (x + h)) ^ 2 :=
    Real.sqrt_pos.mp (root.symm ▸ one_div_pos.mpr (graphSpeed_positive v))
  have lower : c * Real.sqrt (x + h) ≠ -1 := by
    intro endpoint
    rw [endpoint] at interior
    norm_num at interior
  have upper : c * Real.sqrt (x + h) ≠ 1 := by
    intro endpoint
    rw [endpoint] at interior
    norm_num at interior
  have argument := (((hasDerivAt_id' x).add_const h).sqrt positive.ne').const_mul c
  have rate := (Real.hasDerivAt_arcsin lower upper).comp x argument
  have derivative := (descentPrimitiveDerivative c (movingAngle c h x)).comp x rate
  have speed := graphSpeed_positive v
  have depth := Real.sqrt_pos.mpr positive
  have velocity : v = c * Real.sqrt (x + h) * graphSpeed v := (div_eq_iff speed.ne').mp slope
  rw [root, sine] at derivative
  have cancel : 2 * (c * Real.sqrt (x + h)) ^ 2 / c ^ 2 *
      (1 / (1 / graphSpeed v) * (c * (1 / (2 * Real.sqrt (x + h))))) = v := by
    apply Eq.trans _ velocity.symm
    field_simp
  rw [cancel] at derivative
  exact derivative

end
end Zorich.MathematicalAnalysis2.Chapter10
