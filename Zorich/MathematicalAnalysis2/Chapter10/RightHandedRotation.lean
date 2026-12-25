import Zorich.MathematicalAnalysis2.Chapter10.BodyAngularVelocity
import Zorich.MathematicalAnalysis2.Chapter10.BilinearCrossProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.DotProduct

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

open scoped Matrix

-- In a right-handed orthonormal frame, leave the axial component
-- fixed and rotate the perpendicular component towards u × r.
def rightHandedRotation (ω r : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  let speed := Real.sqrt (ω ⬝ᵥ ω)
  let u := speed⁻¹ • ω
  let axial := (u ⬝ᵥ r) • u
  axial + Real.cos (speed * t) • (r - axial) + Real.sin (speed * t) • crossProduct u r

theorem initialRotationPosition (ω r : Fin 3 → ℝ) : rightHandedRotation ω r 0 = r := by
  simp [rightHandedRotation]

-- The unit axis u takes the transverse component to u × r and
-- takes u × r back to the negative transverse component.
private theorem rotationDerivative (u r : Fin 3 → ℝ) (unit : u ⬝ᵥ u = 1)
    (speed t : ℝ) :
    let axial := (u ⬝ᵥ r) • u
    let path := fun s => axial + Real.cos (speed * s) • (r - axial) +
      Real.sin (speed * s) • crossProduct u r
    HasDerivAt path (crossProduct (speed • u) (path t)) t := by
  intro axial path
  have angle : HasDerivAt (fun s => speed * s) speed t := by
    simpa using (hasDerivAt_id' t).const_mul speed
  have derivative := ((hasDerivAt_const t axial).add
    (angle.cos.smul_const (r - axial))).add (angle.sin.smul_const (crossProduct u r))
  have fixed : crossProduct u axial = 0 := by
    rw [show axial = (u ⬝ᵥ r) • u from rfl, map_smul, cross_self, smul_zero]
  have quarterTurn : crossProduct u (crossProduct u r) = axial - r := by
    rw [cross_cross_eq_smul_sub_smul', unit, one_smul]
  have velocity : crossProduct (speed • u) (path t) =
      0 + (-Real.sin (speed * t) * speed) • (r - axial) +
        (Real.cos (speed * t) * speed) • crossProduct u r := by
    unfold path
    rw [map_smul, LinearMap.smul_apply, map_add, map_add, fixed, map_smul, map_smul,
      map_sub, fixed, quarterTurn, zero_add, sub_zero, smul_add, smul_smul, smul_smul]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  rw [velocity]
  exact derivative

-- PDF 89:53–56. The derivative in the fixed frame is [ω,r(t)].
theorem exercise_10_3_5_f (ω r : Fin 3 → ℝ) (t : ℝ) :
    ∃ d : definition_10_3_1 Set.univ (rightHandedRotation ω r) t ℝ,
      (differentialAt d).val 1 = crossProduct ω (rightHandedRotation ω r t) := by
  apply textbookTimeDerivative
  by_cases stationary : ω = 0
  · subst ω
    have constant : rightHandedRotation 0 r = fun _ => r := by
      funext s
      simp [rightHandedRotation]
    rw [constant, map_zero, LinearMap.zero_apply]
    exact hasDerivAt_const t r
  let speed := Real.sqrt (ω ⬝ᵥ ω)
  have nonnegative : 0 ≤ ω ⬝ᵥ ω := Finset.sum_nonneg fun i _ => mul_self_nonneg (ω i)
  have positive : 0 < speed := Real.sqrt_pos.mpr
    (lt_of_le_of_ne nonnegative (Ne.symm (mt dotProduct_self_eq_zero.mp stationary)))
  have unit : (speed⁻¹ • ω) ⬝ᵥ (speed⁻¹ • ω) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← show speed ^ 2 = ω ⬝ᵥ ω from Real.sq_sqrt nonnegative]
    field_simp
  have velocity := rotationDerivative (speed⁻¹ • ω) r unit speed t
  dsimp only at velocity
  rw [smul_inv_smul₀ positive.ne'] at velocity
  exact velocity

abbrev VelocityOfRightHandedRotation := exercise_10_3_5_f

end
end Zorich.MathematicalAnalysis2.Chapter10
