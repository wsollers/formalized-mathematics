import Zorich.MathematicalAnalysis2.Chapter10.ImplicitCoordinates
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

local notation:max "E" d:arg => EuclideanSpace ℝ (Fin d)

variable {m n : ℕ}

-- Use the same standard coordinates for the inputs and outputs as in (10.103).
def euclideanOperatorMatrix (A : E m →L[ℝ] E n) : Matrix (Fin n) (Fin m) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A.toLinearMap

-- The j-th column is the image of the j-th unit vector.
theorem euclideanOperatorMatrix_entry (A : E m →L[ℝ] E n) (i : Fin n) (j : Fin m) :
    euclideanOperatorMatrix A i j = A (EuclideanSpace.basisFun (Fin m) ℝ j) i := by
  rw [euclideanOperatorMatrix, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  rfl

-- Vary one input coordinate and read off one output coordinate.
-- This uses only the differential of the chosen slice.
theorem scalarPartialFromDifferential {G : E m → E n} {u : E m} {A : E m →L[ℝ] E n}
    (differential : HasFDerivAt G A u) (i : Fin n) (j : Fin m) :
    HasDerivAt (fun t : ℝ => G (u + t • EuclideanSpace.basisFun (Fin m) ℝ j) i)
      (euclideanOperatorMatrix A i j) 0 := by
  let axis := EuclideanSpace.basisFun (Fin m) ℝ j
  have velocity : HasDerivAt (fun t : ℝ => u + t • axis) axis 0 := by
    simpa only [zero_add, one_smul, Pi.add_def] using
      (hasDerivAt_const (x := (0 : ℝ)) u).add ((hasDerivAt_id' 0).smul_const axis)
  have column := differential.comp_hasDerivAt_of_eq 0 velocity (by simp)
  rw [euclideanOperatorMatrix_entry]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 column

-- PDF 119:19–48. Apply the column calculation separately to each
-- partial differential at (x,y), keeping the other argument fixed.
theorem p119_l19 {F : E m × E n → E n} {x : E m} {y : E n}
    {A : E m →L[ℝ] E n} {B : E n →L[ℝ] E n}
    (first : HasFDerivAt (fun u => F (u, y)) A x)
    (second : HasFDerivAt (fun v => F (x, v)) B y) :
    (∀ i j, HasDerivAt (fun t : ℝ => implicitComponent F i
      (x + t • EuclideanSpace.basisFun (Fin m) ℝ j, y)) (euclideanOperatorMatrix A i j) 0) ∧
    (∀ i j, HasDerivAt (fun t : ℝ => implicitComponent F i
      (x, y + t • EuclideanSpace.basisFun (Fin n) ℝ j)) (euclideanOperatorMatrix B i j) 0) :=
  ⟨scalarPartialFromDifferential first, scalarPartialFromDifferential second⟩

abbrev MatricesOfImplicitPartialDerivatives := @p119_l19

end
end Zorich.MathematicalAnalysis2.Chapter10
