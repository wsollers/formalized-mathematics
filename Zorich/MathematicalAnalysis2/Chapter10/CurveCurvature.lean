import Zorich.MathematicalAnalysis2.Chapter10.ArcLengthTangent
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Normalize

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

open scoped ContDiff RealInnerProductSpace
open Filter Topology

-- Differentiating the constant squared length gives 2⟨e,e′⟩ = 0.
theorem unitVectorDerivativeOrthogonal {e : ℝ → EuclideanThreeSpace} {s : ℝ}
    (differentiable : DifferentiableAt ℝ e s) (unit : ∀ᶠ t in 𝓝 s, ‖e t‖ = 1) :
    ⟪e s, deriv e s⟫ = 0 := by
  have constant : HasDerivAt (fun t => ‖e t‖ ^ 2) 0 s := by
    apply (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [unit] with t length
    rw [length, one_pow]
  exact (mul_eq_zero.mp (differentiable.hasDerivAt.norm_sq.unique constant)).resolve_left
    (by norm_num)

-- PDF 90:14–16. The principal normal is a unit vector precisely
-- where the derivative of the tangent is nonzero.
def principalNormal (r : ℝ → EuclideanThreeSpace) (s : ℝ) : EuclideanThreeSpace :=
  NormedSpace.normalize (deriv (deriv r) s)

def curveCurvature (r : ℝ → EuclideanThreeSpace) (s : ℝ) : ℝ :=
  ‖deriv (deriv r) s‖

theorem exercise_10_3_6_b {I : Set ℝ} (domain : IsOpen I)
    {r : ℝ → EuclideanThreeSpace} (smooth : ContDiffOn ℝ ∞ r I)
    (natural : arcLengthParametrization r I) {s : ℝ} (inside : s ∈ I) :
    ⟪deriv r s, deriv (deriv r) s⟫ = 0 ∧
    ⟪deriv r s, principalNormal r s⟫ = 0 ∧
    (‖principalNormal r s‖ = 1 ↔ 0 < curveCurvature r s) ∧
    deriv (deriv r) s = curveCurvature r s • principalNormal r s := by
  have tangent := ((contDiffOn_infty_iff_deriv_of_isOpen domain).mp smooth).2
  have differentiable := ((contDiffOn_infty_iff_deriv_of_isOpen domain).mp tangent).1
  have perpendicular : ⟪deriv r s, deriv (deriv r) s⟫ = 0 := by
    apply unitVectorDerivativeOrthogonal (differentiable.differentiableAt (domain.mem_nhds inside))
    filter_upwards [domain.mem_nhds inside] with t member
    exact exercise_10_3_6_a domain smooth natural member
  refine ⟨perpendicular, ?_, ?_, (NormedSpace.norm_smul_normalize _).symm⟩
  · rw [principalNormal, NormedSpace.normalize, real_inner_smul_right, perpendicular, mul_zero]
  · rw [principalNormal, curveCurvature, NormedSpace.norm_normalize_eq_one_iff, norm_pos_iff]

abbrev CurvatureAndPrincipalNormal := @exercise_10_3_6_b

end
end Zorich.MathematicalAnalysis2.Chapter10
