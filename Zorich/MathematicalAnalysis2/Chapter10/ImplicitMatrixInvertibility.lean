import Zorich.MathematicalAnalysis2.Chapter10.ImplicitPartialMatrices
import Zorich.MathematicalAnalysis2.Chapter10.FiniteDomainContinuity
import Zorich.MathematicalAnalysis2.Chapter10.OperatorInversion
import Mathlib.LinearAlgebra.Determinant

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

-- PDF 119:51–54. Take B = F′ᵧ(x₀,y₀). Its matrix uses the
-- same standard basis for the dependent variable and the output.
theorem p119_l51 (B : E →L[ℝ] E) :
    B ∈ invertibleOperators ℝ E E ↔ (euclideanOperatorMatrix B).det ≠ 0 := by
  rw [euclideanOperatorMatrix, LinearMap.det_toMatrix]
  constructor
  · rintro ⟨C, left, _⟩
    -- C B = I forces the two determinants to have product one.
    have cancellation : C.toLinearMap.comp B.toLinearMap = LinearMap.id :=
      LinearMap.ext left
    have product : C.toLinearMap.det * B.toLinearMap.det = 1 := by
      rw [← LinearMap.det_comp, cancellation, LinearMap.det_id]
    intro singular
    rw [singular, mul_zero] at product
    exact zero_ne_one product
  · intro nonsingular
    -- The inverse given by linear algebra is continuous by §10.2 Problem 1(a).
    have unit : IsUnit B.toLinearMap.det := isUnit_iff_ne_zero.mpr nonsingular
    let equivalence := LinearMap.equivOfIsUnitDet unit
    have continuous : Continuous equivalence.symm :=
      exercise_10_2_1_a (K := ℝ) ⟨map_add equivalence.symm, map_smul equivalence.symm⟩
    have represents (v : E) : equivalence v = B v := LinearMap.equivOfIsUnitDet_apply unit v
    refine ⟨⟨equivalence.symm.toLinearMap, continuous⟩, ?_, ?_⟩
    · intro v
      rw [← represents]
      exact equivalence.symm_apply_apply v
    · intro w
      rw [← represents]
      exact equivalence.apply_symm_apply w

abbrev SecondPartialInvertibleIffMatrixNonsingular := @p119_l51

end
end Zorich.MathematicalAnalysis2.Chapter10
