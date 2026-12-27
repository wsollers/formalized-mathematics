import Zorich.MathematicalAnalysis2.Chapter10.VelocityPartial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {a b : ℝ} {L : LagrangianPoint → ℝ}

-- PDF 108:24–25. A C¹ curve belongs to C² on [a,b] when its
-- derivative itself belongs to C¹ on that same closed interval.
def twiceContinuouslyDifferentiableCurve (f : differentiableCurves a b) : Prop :=
  ∃ v : differentiableCurves a b, v.val.1 = f.val.2

private theorem trajectoryDerivative {f v : differentiableCurves a b}
    (velocity : v.val.1 = f.val.2) {x : ℝ} (inside : x ∈ Icc a b) :
    HasDerivWithinAt (trajectory f)
      (WithLp.toLp 2 ![1, curveIntegrand f.val.2 x, curveIntegrand v.val.2 x]) (Icc a b) x := by
  let path := fun t => ![t, curveIntegrand f.val.1 t, curveIntegrand f.val.2 t]
  have slope : HasDerivWithinAt path
      ![1, curveIntegrand f.val.2 x, curveIntegrand v.val.2 x] (Icc a b) x := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    fin_cases i
    · exact (hasDerivAt_id' x).hasDerivWithinAt
    · rw [curveIntegrandAt _ inside]
      exact f.property ⟨x, inside⟩
    have dv := v.property ⟨x, inside⟩
    rw [velocity] at dv
    rw [curveIntegrandAt v.val.2 inside]
    exact dv
  let tuple := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  exact (tuple.hasFDerivAt.comp_hasDerivWithinAt x slope)

-- The derivative along x ↦ (x,f(x),f′(x)) is continuous up to
-- the endpoints. Use the three numerical partials of G = ∂₃L
-- to display it as a sum of continuous products.
theorem velocityAlongTrajectory (smooth : continuousOrder ℝ univ L 2)
    {f : differentiableCurves a b} (regular : twiceContinuouslyDifferentiableCurve f) :
    ∃ D : ℝ → ℝ, ContinuousOn D (Icc a b) ∧ ∀ x ∈ Icc a b,
      HasDerivWithinAt (velocityPartial L ∘ trajectory f) (D x) (Icc a b) x := by
  obtain ⟨v, velocity⟩ := regular
  let G := velocityPartial L
  let P := fun i x => lagrangianPartial G (trajectory f x) i
  have smoothG := (velocityPartialRegular smooth).2
  have continuous (i : Fin 3) : ContinuousOn (P i) (Icc a b) :=
    (lagrangianPartial_continuous smoothG i).comp_continuousOn (trajectoryContinuous f)
  refine ⟨fun x => P 0 x + P 1 x * curveIntegrand f.val.2 x + P 2 x * curveIntegrand v.val.2 x,
    ((continuous 0).add ((continuous 1).mul (curveIntegrandContinuous _))).add
      ((continuous 2).mul (curveIntegrandContinuous _)), ?_⟩
  intro x inside
  obtain ⟨d, _⟩ := smoothG
  have slope := (lagrangianDerivative d (trajectory f x)).comp_hasDerivWithinAt x
    (trajectoryDerivative velocity inside)
  change HasDerivWithinAt _ ((differentialAt (d.2 (trajectory f x) (mem_univ _))).val
    (WithLp.toLp 2 ![1, curveIntegrand f.val.2 x, curveIntegrand v.val.2 x])) _ _ at slope
  rw [lagrangianDerivative_apply d, Fin.sum_univ_three] at slope
  change HasDerivWithinAt _ (P 0 x * 1 + P 1 x * curveIntegrand f.val.2 x +
    P 2 x * curveIntegrand v.val.2 x) _ _ at slope
  rwa [mul_one] at slope

end
end Zorich.MathematicalAnalysis2.Chapter10
