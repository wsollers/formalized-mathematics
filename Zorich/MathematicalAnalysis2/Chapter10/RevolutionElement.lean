import Zorich.MathematicalAnalysis2.Chapter10.AxisContact
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {a b A B : ℝ}

-- PDF 112:39–42. Check the geometric interpretation of the
-- area functional. The meridian and parallel provide the two
-- coordinate directions of the parametrization.
def revolutionPoint (f : ℝ → ℝ) (x θ : ℝ) :=
  (x, f x * Real.cos θ, f x * Real.sin θ)

def meridianTangent (v θ : ℝ) : ℝ × ℝ × ℝ :=
  (1, v * Real.cos θ, v * Real.sin θ)

def parallelTangent (r θ : ℝ) : ℝ × ℝ × ℝ :=
  (0, r * -Real.sin θ, r * Real.cos θ)

theorem revolutionTangents (g : differentiableCurves a b) (x : ℝ) (member : x ∈ Icc a b)
    (θ : ℝ) :
    let f := curveIntegrand g.val.1
    HasDerivWithinAt (fun t => revolutionPoint f t θ)
      (meridianTangent (curveIntegrand g.val.2 x) θ) (Icc a b) x ∧
    HasDerivAt (revolutionPoint f x) (parallelTangent (f x) θ) θ := by
  intro f
  have slope : HasDerivWithinAt f (curveIntegrand g.val.2 x) (Icc a b) x := by
    rw [curveIntegrandAt _ member]
    exact g.property ⟨x, member⟩
  exact ⟨(hasDerivWithinAt_id x _).prodMk
      ((slope.mul_const (Real.cos θ)).prodMk (slope.mul_const (Real.sin θ))),
    (hasDerivAt_const θ x).prodMk (((Real.hasDerivAt_cos θ).const_mul (f x)).prodMk
      ((Real.hasDerivAt_sin θ).const_mul (f x)))⟩

private def scalarProduct (u v : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def parallelogramArea (u v : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt (scalarProduct u u * scalarProduct v v - scalarProduct u v ^ 2)

theorem revolutionElement (r v θ : ℝ) (nonnegative : 0 ≤ r) :
    parallelogramArea (meridianTangent v θ) (parallelTangent r θ) = r * graphSpeed v := by
  have normal : scalarProduct (meridianTangent v θ) (parallelTangent r θ) = 0 := by
    simp only [scalarProduct, meridianTangent, parallelTangent]
    ring
  have horizontal : scalarProduct (meridianTangent v θ) (meridianTangent v θ) = 1 + v ^ 2 := by
    simp only [scalarProduct, meridianTangent]
    linear_combination v ^ 2 * Real.sin_sq_add_cos_sq θ
  have vertical : scalarProduct (parallelTangent r θ) (parallelTangent r θ) = r ^ 2 := by
    simp only [scalarProduct, parallelTangent]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  rw [parallelogramArea, normal, horizontal, vertical, zero_pow (by decide : 2 ≠ 0),
    sub_zero, mul_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq nonnegative]
  rfl

-- Integrate the area of the tangent parallelogram over one
-- full turn. The same density vanishes at a zero radius.
theorem areaOfRevolution (ordered : a ≤ b) {g : differentiableCurves a b}
    (admissible : g ∈ nonnegativeMeridians ordered A B) :
    revolutionArea g = ∫ x in a..b, ∫ θ in (0 : ℝ)..2 * Real.pi,
      parallelogramArea (meridianTangent (curveIntegrand g.val.2 x) θ)
        (parallelTangent (curveIntegrand g.val.1 x) θ) := by
  rw [revolutionArea, formula_10_71, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x member
  rw [uIcc_of_le ordered] at member
  have radius : 0 ≤ curveIntegrand g.val.1 x := by
    rw [curveIntegrandAt _ member]
    exact admissible.2 _
  simp only [revolutionElement _ _ _ radius, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rfl

end
end Zorich.MathematicalAnalysis2.Chapter10
