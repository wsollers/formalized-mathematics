import Zorich.MathematicalAnalysis2.Chapter10.ReleaseBoundary
import Zorich.MathematicalAnalysis2.Chapter10.VelocityAlongTrajectory

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {b : ℝ} {f : differentiableCurves 0 b}

-- PDF 112:43–46. Factor out the worst possible singularity
-- from the derivative. The remaining coefficient is continuous.
def slopeRate (r : ℝ → ℝ) (x : ℝ) := depthWeight x * r x / x

theorem weightedSlopeDerivative (regular : twiceContinuouslyDifferentiableCurve f) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Icc 0 b) ∧ ∀ x ∈ Ioc 0 b,
      HasDerivWithinAt (weightedSlope f) (slopeRate r x) (Icc 0 b) x := by
  obtain ⟨D, continuousD, derivative⟩ := velocityAlongTrajectory graphLengthRegularity regular
  refine ⟨fun x => x * D x - slopeCoefficient f x / 2,
    (continuousOn_id.mul continuousD).sub ((slopeCoefficientContinuous f).div_const 2), ?_⟩
  intro x inside
  have positive : 0 < x := inside.1
  have root : 0 < Real.sqrt x := Real.sqrt_pos.mpr positive
  have weight := (Real.hasDerivAt_sqrt positive.ne').inv root.ne'
  have coefficient : HasDerivWithinAt (slopeCoefficient f) (D x) (Icc 0 b) x :=
    derivative x ⟨positive.le, inside.2⟩
  rw [show weightedSlope f = fun t => depthWeight t * slopeCoefficient f t from
    funext (weightedSlope_eq f)]
  convert weight.hasDerivWithinAt.mul coefficient using 1 <;> try rfl
  unfold slopeRate depthWeight
  simp only [Pi.inv_apply]
  field_simp
  simp only [Real.sq_sqrt positive.le]
  ring

end
end Zorich.MathematicalAnalysis2.Chapter10
