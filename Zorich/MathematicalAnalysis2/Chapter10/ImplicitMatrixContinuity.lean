import Zorich.MathematicalAnalysis2.Chapter10.ImplicitPartialMatrices
import Zorich.MathematicalAnalysis2.Chapter10.FiniteDomainContinuity

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

local notation:max "E" d:arg => EuclideanSpace ℝ (Fin d)

variable {m n : ℕ}

-- Writing down the entries in the standard bases is a linear isomorphism.
-- In both directions its domain has finite dimension, so §10.2 Problem 1(a)
-- compares the operator topology with the topology of the array of entries.
def operatorEntryHomeomorphism (m n : ℕ) :
    (E m →L[ℝ] E n) ≃ₜ (Fin n → Fin m → ℝ) := by
  let coordinates : (E m →L[ℝ] E n) ≃ₗ[ℝ] (Fin n → Fin m → ℝ) :=
    LinearMap.toContinuousLinearMap.symm.trans
      ((LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).trans (Matrix.ofLinearEquiv ℝ).symm)
  refine ⟨coordinates.toEquiv, ?_, ?_⟩
  · exact exercise_10_2_1_a (K := ℝ) ⟨map_add coordinates, map_smul coordinates⟩
  · exact exercise_10_2_1_a (K := ℝ) ⟨map_add coordinates.symm, map_smul coordinates.symm⟩

-- PDF 119:49–50. Take A to be either F′ₓ or F′ᵧ. The argument
-- works at any point, including a point in a restricted domain.
theorem p119_l49 {S : Type*} [TopologicalSpace S]
    (A : S → E m →L[ℝ] E n) (p : S) :
    ContinuousAt A p ↔
      ∀ i j, ContinuousAt (fun q => euclideanOperatorMatrix (A q) i j) p := by
  rw [← (operatorEntryHomeomorphism m n).comp_continuousAt_iff A p]
  -- Pass first to rows, then to the individual entries of each row.
  rw [continuousAt_pi]
  exact forall_congr' fun _ => continuousAt_pi

abbrev PartialDerivativeContinuousIffEntriesContinuous := @p119_l49

end
end Zorich.MathematicalAnalysis2.Chapter10
