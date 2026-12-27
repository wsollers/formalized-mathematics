import Zorich.MathematicalAnalysis2.Chapter10.FixedEndpointVariations
import Zorich.MathematicalAnalysis2.Chapter10.SmoothPathLength
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

-- PDF 108:38–47. The two Cartesian coordinates of the graph
-- are x and f(x). Take the Euclidean norm in the plane.
def planeGraph (f : differentiableCurves 0 1) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, curveIntegrand f.val.1 x]

theorem planeGraphEndpoints {f : differentiableCurves 0 1}
    (fixed : f ∈ fixedEndpointCurves zero_le_one 0 0) :
    planeGraph f 0 = WithLp.toLp 2 ![(0 : ℝ), 0] ∧
    planeGraph f 1 = WithLp.toLp 2 ![(1 : ℝ), 0] := by
  constructor
  · rw [planeGraph, curveIntegrandAt _ (left_mem_Icc.mpr zero_le_one), fixed.1]
  rw [planeGraph, curveIntegrandAt _ (right_mem_Icc.mpr zero_le_one), fixed.2]

-- The velocity (1,f′(x)) includes the one-sided velocities
-- at the endpoints of the parameter interval.
theorem planeGraphVelocity (f : differentiableCurves 0 1) {x : ℝ}
    (inside : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (planeGraph f) (WithLp.toLp 2 ![1, curveIntegrand f.val.2 x])
      (Icc (0 : ℝ) 1) x := by
  have velocity : HasDerivWithinAt (fun t => ![t, curveIntegrand f.val.1 t])
      ![1, curveIntegrand f.val.2 x] (Icc (0 : ℝ) 1) x := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    fin_cases i
    · exact (hasDerivAt_id' x).hasDerivWithinAt
    rw [curveIntegrandAt f.val.2 inside]
    exact f.property ⟨x, inside⟩
  let pair := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  exact pair.hasFDerivAt.comp_hasDerivWithinAt x velocity

def graphLengthIntegrand (z : LagrangianPoint) : ℝ := Real.sqrt (1 + (z 2) ^ 2)

-- PDF 108:47–109:6. The speed is the length of the velocity.
-- Only the third argument of the Lagrangian is used.
theorem graphArcLength (f : differentiableCurves 0 1) :
    IntervalIntegrable (fun x => Real.sqrt (1 + curveIntegrand f.val.2 x ^ 2)) volume 0 1 ∧
    smoothPathLength (planeGraph f) =
      (∫ x in (0 : ℝ)..1, Real.sqrt (1 + curveIntegrand f.val.2 x ^ 2)) ∧
    smoothPathLength (planeGraph f) = formula_10_71 0 1 graphLengthIntegrand f := by
  have continuous : ContinuousOn (fun x => Real.sqrt (1 + curveIntegrand f.val.2 x ^ 2))
      (Icc (0 : ℝ) 1) :=
    (continuousOn_const.add ((curveIntegrandContinuous f.val.2).pow 2)).sqrt
  suffices length : smoothPathLength (planeGraph f) =
      ∫ x in (0 : ℝ)..1, Real.sqrt (1 + curveIntegrand f.val.2 x ^ 2) from
    ⟨continuous.intervalIntegrable_of_Icc zero_le_one, length, length⟩
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x inside
  have velocity := (planeGraphVelocity f (Ioo_subset_Icc_self inside)).hasDerivAt
    (Icc_mem_nhds inside.1 inside.2)
  change ‖deriv (planeGraph f) x‖ = _
  rw [velocity.deriv, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change Real.sqrt (‖(1 : ℝ)‖ ^ 2 + ‖curveIntegrand f.val.2 x‖ ^ 2) = _
  rw [norm_one, one_pow, Real.norm_eq_abs, sq_abs]

end
end Zorich.MathematicalAnalysis2.Chapter10
