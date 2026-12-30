import Zorich.MathematicalAnalysis2.Chapter10.ImplicitJacobianFormula

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology

variable {m : ℕ}
local notation:max "E" d:arg => EuclideanSpace ℝ (Fin d)

-- In the coordinates of (10.103) a scalar output is its sole entry.
-- The row lists the derivatives along all m input axes.
def scalarDerivativeRow (g : E m → E 1) (x : E m) (j : Fin m) : ℝ :=
  deriv (fun t : ℝ => g (x + t • EuclideanSpace.basisFun (Fin m) ℝ j) 0) 0

-- PDF 121:9–13. In the y variable the row itself has just one entry.
-- To invert the matrix it suffices to invert this number.
theorem p121_l09 (g : E 1 → E 1) (y : E 1) :
    coordinateJacobian g y = !![scalarDerivativeRow g y 0] ∧
    (scalarDerivativeRow g y 0 ≠ 0 →
      (coordinateJacobian g y)⁻¹ = !![(scalarDerivativeRow g y 0)⁻¹]) := by
  have single : coordinateJacobian g y = !![scalarDerivativeRow g y 0] := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rfl
  refine ⟨single, fun nonzero => Matrix.inv_eq_left_inv ?_⟩
  rw [single]
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [Matrix.mul_apply, nonzero]

-- PDF 121:14–29. In the general Jacobian identity the left factor
-- on the right is now a scalar. The other two matrices are rows.
theorem formula_10_105 {x : E m} {f : E m → E 1} {F : E m × E 1 → E 1}
    {D : E m × E 1 →L[ℝ] E 1} (atPoint : ContinuousAt f x)
    (zeros : ∀ᶠ t in 𝓝 x, F (t, f t) = 0)
    (derivative : HasFDerivAt F D (x, f x))
    (nonzero : scalarDerivativeRow (fun y => F (x,y)) (f x) 0 ≠ 0) :
    scalarDerivativeRow f x =
      -(scalarDerivativeRow (fun y => F (x,y)) (f x) 0)⁻¹ •
        scalarDerivativeRow (fun u => F (u,f x)) x := by
  have second : HasFDerivAt (fun y => F (x,y)) (secondPartialOperator D) (f x) :=
    derivative.comp (f x) ((hasFDerivAt_const (𝕜 := ℝ) x (f x)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) (f x)))
  have regular : secondPartialOperator D ∈ invertibleOperators ℝ (E 1) (E 1) := by
    rw [p119_l51, ← coordinateJacobianOfDifferential second, Matrix.det_fin_one]
    exact nonzero
  have matrices := implicitJacobianAt atPoint zeros derivative regular
  rw [(p121_l09 _ _).2 nonzero] at matrices
  funext j
  have entry := congrArg (fun A : Matrix (Fin 1) (Fin m) ℝ => A 0 j) matrices
  simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_one, Pi.smul_apply,
    smul_eq_mul, neg_mul] at entry ⊢
  exact entry

abbrev SingleEntryPartialDerivativeMatrix := p121_l09
abbrev ScalarImplicitDerivativeRow := @formula_10_105

end
end Zorich.MathematicalAnalysis2.Chapter10
