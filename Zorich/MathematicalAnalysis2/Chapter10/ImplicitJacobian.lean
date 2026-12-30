import Zorich.MathematicalAnalysis2.Chapter10.ImplicitCoordinateSmoothness
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology

variable {m n : ℕ}
local notation:max "E" d:arg => EuclideanSpace ℝ (Fin d)

-- Each entry is the scalar derivative in the indicated input coordinate.
def coordinateJacobian (g : E m → E n) (x : E m) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j => deriv
    (fun t : ℝ => g (x + t • EuclideanSpace.basisFun (Fin m) ℝ j) i) 0

theorem coordinateJacobianOfDifferential {g : E m → E n} {x : E m} {A : E m →L[ℝ] E n}
    (derivative : HasFDerivAt g A x) : coordinateJacobian g x = euclideanOperatorMatrix A := by
  ext i j
  exact (scalarPartialFromDifferential derivative i j).deriv

-- Represent the composition in (10.101) in the three standard bases.
-- In the middle space use the same basis in both factors.
private theorem matrixOfOperatorComposition {k : ℕ} (C : E n →L[ℝ] E k) (A : E m →L[ℝ] E n) :
    euclideanOperatorMatrix (C.comp A) = euclideanOperatorMatrix C * euclideanOperatorMatrix A :=
  LinearMap.toMatrix_comp _ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis _
    C.toLinearMap A.toLinearMap

theorem matrixOfImplicitDifferential (D : E m × E n →L[ℝ] E n)
    (regular : secondPartialOperator D ∈ invertibleOperators ℝ (E n) (E n)) :
    euclideanOperatorMatrix (implicitDifferential D) =
      -((euclideanOperatorMatrix (secondPartialOperator D))⁻¹ *
        euclideanOperatorMatrix (firstPartialOperator D)) := by
  let B := secondPartialOperator D
  let C := operatorInverse B
  have identity : C.toLinearMap.comp B.toLinearMap = LinearMap.id :=
    LinearMap.ext (operatorInverse_spec regular).1
  have inverse : (euclideanOperatorMatrix B)⁻¹ = euclideanOperatorMatrix C := by
    apply Matrix.inv_eq_left_inv
    rw [← matrixOfOperatorComposition]
    unfold euclideanOperatorMatrix
    change LinearMap.toMatrix _ _ (C.toLinearMap.comp B.toLinearMap) = 1
    rw [identity, LinearMap.toMatrix_id]
  rw [show secondPartialOperator D = B from rfl, inverse, ← matrixOfOperatorComposition]
  exact map_neg (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) (C.comp (firstPartialOperator D)).toLinearMap

-- PDF 120:49–121:8. The differential of f is evaluated at x.
-- Evaluate both partials of F at the corresponding point of the graph.
theorem implicitJacobianAt {x : E m} {f : E m → E n} {F : E m × E n → E n}
    {D : E m × E n →L[ℝ] E n} (atPoint : ContinuousAt f x)
    (zeros : ∀ᶠ t in 𝓝 x, F (t, f t) = 0)
    (derivative : HasFDerivAt F D (x, f x))
    (regular : secondPartialOperator D ∈ invertibleOperators ℝ (E n) (E n)) :
    coordinateJacobian f x =
      -((coordinateJacobian (fun v => F (x,v)) (f x))⁻¹ *
        coordinateJacobian (fun u => F (u,f x)) x) := by
  have first : HasFDerivAt (fun u => F (u,f x)) (firstPartialOperator D) x :=
    derivative.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) (f x) x))
  have second : HasFDerivAt (fun v => F (x,v)) (secondPartialOperator D) (f x) :=
    derivative.comp (f x) ((hasFDerivAt_const (𝕜 := ℝ) x (f x)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) (f x)))
  have expansion : definition_10_3_2 univ F (x,f x) (textbookOperator D) :=
    ⟨by simp, fun h => F ((x,f x) + h) - F (x,f x) - D h,
      fun _ _ => (add_sub_cancel _ _).symm,
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp derivative).mono nhdsWithin_le_nhds⟩
  have solution := operatorDerivativeOfExpansion
    (implicitDerivativeOfExpansion (U := {t | F (t, f t) = 0}) zeros atPoint
      (fun _ h => ⟨mem_univ _, h⟩) expansion regular)
  rw [coordinateJacobianOfDifferential solution, coordinateJacobianOfDifferential first,
    coordinateJacobianOfDifferential second]
  exact matrixOfImplicitDifferential D regular

end
end Zorich.MathematicalAnalysis2.Chapter10
