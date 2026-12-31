import Zorich.MathematicalAnalysis2.Chapter10.ImplicitJacobian
import Zorich.MathematicalAnalysis2.Chapter10.CompactImplicitDifferential

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology

local notation:max "E" d:arg => EuclideanSpace ℝ (Fin d)
variable {m n k : ℕ}

-- PDF 122:7–9. A single numerical equation with two dependent
-- variables gives a row of length two. No such row has a left inverse.
theorem exercise_10_7_3_b_obstruction (row : E 2 →L[ℝ] ℝ) :
    row ∉ invertibleOperators ℝ (E 2) ℝ := by
  intro regular
  have injective : Function.Injective row.toLinearMap :=
    (operatorInverse_spec regular).1.injective
  have dimension := LinearMap.finrank_le_finrank_of_injective injective
  rw [finrank_euclideanSpace_fin, Module.finrank_self] at dimension
  norm_num at dimension

private theorem productMatrix (U : E n →L[ℝ] E k) (V : E m →L[ℝ] E n) :
    euclideanOperatorMatrix (U.comp V) = euclideanOperatorMatrix U * euclideanOperatorMatrix V :=
  LinearMap.toMatrix_comp _ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis _
    U.toLinearMap V.toLinearMap

private theorem differenceMatrix (U V : E m →L[ℝ] E n) :
    euclideanOperatorMatrix (U - V) = euclideanOperatorMatrix U - euclideanOperatorMatrix V :=
  map_sub (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) U.toLinearMap V.toLinearMap

private theorem inverseMatrix {U : E n →L[ℝ] E n}
    (regular : U ∈ invertibleOperators ℝ (E n) (E n)) :
    euclideanOperatorMatrix (operatorInverse U) = (euclideanOperatorMatrix U)⁻¹ := by
  have identity : (operatorInverse U).toLinearMap.comp U.toLinearMap = LinearMap.id :=
    LinearMap.ext (operatorInverse_spec regular).1
  symm
  apply Matrix.inv_eq_left_inv
  rw [← productMatrix]
  unfold euclideanOperatorMatrix
  change LinearMap.toMatrix _ _ ((operatorInverse U).toLinearMap.comp U.toLinearMap) = 1
  rw [identity, LinearMap.toMatrix_id]

-- For component i, row j of its Hessian fixes the direction
-- h₂ = eⱼ. Column k then evaluates the result at h₁ = eₖ.
def implicitComponentHessian (f : E m → E n) (x : E m) (i : Fin n) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j k => fderiv ℝ (fderiv ℝ f) x
    (EuclideanSpace.basisFun (Fin m) ℝ j) (EuclideanSpace.basisFun (Fin m) ℝ k) i

-- For the second differential fix the direction of variation h₂.
-- The columns of the resulting n by m matrix give all values
-- with h₁ a coordinate vector. Varying h₂ gives the whole form.
def implicitMatrixForms (m n : ℕ) : Prop :=
  ∀ {f : E m → E n} {x : E m} {D : E m × E n → (E m × E n) →L[ℝ] E n},
    (∀ᶠ t in 𝓝 x, HasFDerivAt f (implicitDifferential (D (t,f t))) t) →
    DifferentiableAt ℝ D (x,f x) →
    secondPartialOperator (D (x,f x)) ∈ invertibleOperators ℝ (E n) (E n) →
    let A := D (x,f x)
    let Jx := euclideanOperatorMatrix (firstPartialOperator A)
    let Jy := euclideanOperatorMatrix (secondPartialOperator A)
    let L := fderiv ℝ f x
    let H := fderiv ℝ D (x,f x)
    let xx := firstPartialOperator (variationOfFirstPartial H)
    let xy := secondPartialOperator (variationOfFirstPartial H)
    let yx := firstPartialOperator (variationOfSecondPartial H)
    let yy := secondPartialOperator (variationOfSecondPartial H)
    let variation := fun h₂ : E m =>
      Jy⁻¹ * (euclideanOperatorMatrix ((yx + yy.comp L) h₂) * (Jy⁻¹ * Jx) -
        euclideanOperatorMatrix ((xx + xy.comp L) h₂))
    coordinateJacobian f x = -(Jy⁻¹ * Jx) ∧
    (∀ h₂ : E m, euclideanOperatorMatrix (fderiv ℝ (fderiv ℝ f) x h₂) = variation h₂) ∧
    ∀ i, implicitComponentHessian f x i = Matrix.of fun j k =>
      variation (EuclideanSpace.basisFun (Fin m) ℝ j) i k

theorem matrixFormsOfImplicitDifferentials (m n : ℕ) : implicitMatrixForms m n := by
  intro f x D first second regular A Jx Jy L H xx xy yx yy variation
  have along (h₂ : E m) :
      euclideanOperatorMatrix (fderiv ℝ (fderiv ℝ f) x h₂) = variation h₂ := by
    let B := operatorInverse (secondPartialOperator A)
    let U := (yx + yy.comp L) h₂
    let V := (xx + xy.comp L) h₂
    have form : fderiv ℝ (fderiv ℝ f) x h₂ =
        B.comp (U.comp (B.comp (firstPartialOperator A)) - V) :=
      ContinuousLinearMap.ext fun h₁ =>
        formula_10_102_corrected first second regular h₁ h₂
    have inverse : euclideanOperatorMatrix B = Jy⁻¹ := inverseMatrix regular
    rw [form, productMatrix, differenceMatrix, productMatrix, productMatrix, inverse]
  refine ⟨?_, along, ?_⟩
  · rw [coordinateJacobianOfDifferential first.self_of_nhds]
    exact matrixOfImplicitDifferential _ regular
  · intro i
    ext j k
    rw [Matrix.of_apply, ← along, euclideanOperatorMatrix_entry]
    rfl

-- PDF 122:7–9. With two independent coordinates and a scalar y
-- the answer is a row of length two. With a scalar x and two
-- dependent coordinates, take two equations and obtain a column.
theorem exercise_10_7_3_b_corrected : implicitMatrixForms 2 1 ∧ implicitMatrixForms 1 2 :=
  ⟨matrixFormsOfImplicitDifferentials 2 1, matrixFormsOfImplicitDifferentials 1 2⟩

abbrev ScalarRowCannotInvertTwoVariables := exercise_10_7_3_b_obstruction
abbrev RowAndColumnImplicitMatrixForms := exercise_10_7_3_b_corrected

end
end Zorich.MathematicalAnalysis2.Chapter10
