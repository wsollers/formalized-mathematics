import Zorich.MathematicalAnalysis2.Chapter10.IntegralFunctionalNorm
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

-- PDF 106:18–25. Record a C¹ function together with its continuous
-- derivative. Within the interval the derivative is two-sided in
-- the interior and one-sided at either endpoint.
def differentiableCurves (a b : ℝ) :
    Submodule ℝ (ScalarCurve ℝ a b × ScalarCurve ℝ a b) where
  carrier := {p | ∀ t : Icc a b, HasDerivWithinAt (curveIntegrand p.1) (p.2 t) (Icc a b) t}
  zero_mem' := by
    intro t
    exact (hasDerivWithinAt_const t.val (Icc a b) (0 : ℝ)).congr_of_mem
      (fun x member => curveIntegrandAt _ member) t.property
  add_mem' := by
    intro p q dp dq t
    apply ((dp t).add (dq t)).congr_of_mem _ t.property
    intro x member
    change curveIntegrand (p.1 + q.1) x = curveIntegrand p.1 x + curveIntegrand q.1 x
    simp only [curveIntegrandAt _ member, ContinuousMap.add_apply]
  smul_mem' := by
    intro c p dp t
    apply ((dp t).const_mul c).congr_of_mem _ t.property
    intro x member
    change curveIntegrand (c • p.1) x = c * curveIntegrand p.1 x
    rw [curveIntegrandAt _ member, curveIntegrandAt _ member, ContinuousMap.smul_apply,
      smul_eq_mul]

variable {a b : ℝ}

-- The interval determines both values at the endpoints. On a
-- nondegenerate segment the derivative data are forced by f.
theorem differentiableCurves_ext (ordered : a < b) {f g : differentiableCurves a b}
    (same : f.val.1 = g.val.1) : f = g := by
  apply Subtype.ext
  refine Prod.ext same (ContinuousMap.ext fun t => ?_)
  have derivative := f.property t
  rw [same] at derivative
  exact UniqueDiffWithinAt.eq_deriv (Icc a b) (uniqueDiffOn_Icc ordered t t.property)
    derivative (g.property t)

-- The product norm is precisely the maximum of the two
-- uniform norms used in Example 1.
theorem differentiableCurves_norm (f : differentiableCurves a b) :
    ‖f‖ = max ‖f.val.1‖ ‖f.val.2‖ := rfl

end
end Zorich.MathematicalAnalysis2.Chapter10
