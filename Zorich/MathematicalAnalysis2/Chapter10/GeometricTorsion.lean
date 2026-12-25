import Zorich.MathematicalAnalysis2.Chapter10.FrenetFormulas

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

open scoped ContDiff RealInnerProductSpace Matrix

-- PDF 90:31–32. As in Exercise 5, find a single angular velocity
-- whose cross product gives the derivative of each frame vector.
def frenetAngularVelocity (r : ℝ → EuclideanThreeSpace) (s : ℝ) : EuclideanThreeSpace :=
  curveTorsion r s • deriv r s + curveCurvature r s • curveBinormal r s

-- Its component about the tangent is torsion. The osculating plane
-- has unit normal e₃, which turns at speed |τ| per unit arc length.
theorem p090_l31 {I : Set ℝ} (domain : IsOpen I)
    {r : ℝ → EuclideanThreeSpace} (smooth : ContDiffOn ℝ ∞ r I)
    (natural : arcLengthParametrization r I) {s : ℝ} (inside : s ∈ I)
    (positive : 0 < curveCurvature r s) :
    let spin := frenetAngularVelocity r s
    (deriv (deriv r) s).ofLp = crossProduct spin.ofLp (deriv r s).ofLp ∧
    (deriv (principalNormal r) s).ofLp = crossProduct spin.ofLp (principalNormal r s).ofLp ∧
    (deriv (curveBinormal r) s).ofLp = crossProduct spin.ofLp (curveBinormal r s).ofLp ∧
    ⟪spin, deriv r s⟫ = curveTorsion r s ∧ ‖deriv (curveBinormal r) s‖ = |curveTorsion r s| := by
  obtain ⟨frame, tangentRate, normalRate, binormalRate⟩ :=
    exercise_10_3_6_c_corrected domain smooth natural inside positive
  let u := (deriv r s).ofLp
  let v := (principalNormal r s).ofLp
  let w := (curveBinormal r s).ofLp
  have tangentLength : ‖deriv r s‖ = 1 := frame.1 0
  have normalLength : ‖principalNormal r s‖ = 1 := frame.1 1
  have unitTangent : u ⬝ᵥ u = 1 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      (real_inner_self_eq_norm_sq (deriv r s)).trans (by rw [tangentLength, one_pow])
  have unitNormal : v ⬝ᵥ v = 1 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      (real_inner_self_eq_norm_sq (principalNormal r s)).trans (by rw [normalLength, one_pow])
  have perpendicular : v ⬝ᵥ u = 0 := by
    have orthogonal : ⟪deriv r s, principalNormal r s⟫ = 0 :=
      frame.2 (show (0 : Fin 3) ≠ 1 by decide)
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using orthogonal
  have binormalCrossTangent : crossProduct w u = v := by
    change crossProduct (crossProduct u v) u = v
    rw [cross_cross_eq_smul_sub_smul, unitTangent, perpendicular, one_smul, zero_smul, sub_zero]
  have binormalCrossNormal : crossProduct w v = -u := by
    change crossProduct (crossProduct u v) v = -u
    rw [cross_cross_eq_smul_sub_smul, dotProduct_comm u v, perpendicular, unitNormal, zero_smul,
      one_smul, zero_sub]
  have tangentCrossBinormal : crossProduct u w = -v := by
    rw [← cross_anticomm, binormalCrossTangent]
  have orthogonalTangent : ⟪curveBinormal r s, deriv r s⟫ = 0 :=
    frame.2 (show (2 : Fin 3) ≠ 0 by decide)
  intro spin
  have action (x : Fin 3 → ℝ) : crossProduct spin.ofLp x =
      curveTorsion r s • crossProduct u x + curveCurvature r s • crossProduct w x := by
    change crossProduct (curveTorsion r s • u + curveCurvature r s • w) x = _
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [tangentRate, action, cross_self, binormalCrossTangent, smul_zero, zero_add]
    rfl
  · rw [normalRate, action, binormalCrossNormal, smul_neg, add_comm]
    simp only [neg_smul]
    rfl
  · rw [binormalRate, action, tangentCrossBinormal, cross_self, smul_zero, add_zero, smul_neg, neg_smul]
    rfl
  · unfold spin frenetAngularVelocity
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, orthogonalTangent,
      real_inner_self_eq_norm_sq, tangentLength, one_pow, mul_one, mul_zero, add_zero]
  · rw [binormalRate, norm_smul, norm_neg, Real.norm_eq_abs, normalLength, mul_one]

abbrev GeometricMeaningOfTorsion := @p090_l31

end
end Zorich.MathematicalAnalysis2.Chapter10
