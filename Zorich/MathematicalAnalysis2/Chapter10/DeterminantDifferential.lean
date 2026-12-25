import Zorich.MathematicalAnalysis2.Chapter10.MultilinearDifferential
import Zorich.MathematicalAnalysis2.Chapter10.FiniteDomainContinuity
import Mathlib.LinearAlgebra.Determinant

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ENNReal

variable {K : Type*} [RCLike K] {n : ℕ} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] (basis : Module.Basis (Fin n) K X)

-- As in §10.2, Example 8, the vector with index i supplies row i.
def determinantOfRows (v : Fin n → X) : K :=
  (Matrix.of fun i j => basis.coord j (v i)).det

-- PDF 83:38–45. Apply Example 5 to the coordinate determinant.
-- Any fixed basis works because the multilinear norm is finite.
theorem example_10_3_5_e {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : PiLp p (fun _ : Fin n => X)) :
    ∃ d : definition_10_3_1 Set.univ
        (fun u : PiLp p (fun _ : Fin n => X) => determinantOfRows basis u.ofLp) x K,
      ∀ h : PiLp p (fun _ : Fin n => X),
        (differentialAt d).val h = ∑ i, determinantOfRows basis
          (Function.update x.ofLp i (h i)) := by
  letI : FiniteDimensional K X := Module.Finite.of_basis basis
  let determinant := basis.det.toMultilinearMap
  have rows (v : Fin n → X) : determinantOfRows basis v = determinant v := by
    unfold determinantOfRows
    rw [← Matrix.det_transpose]
    exact (basis.det_apply v).symm
  have continuous : Continuous determinant :=
    ((proposition_10_2_1 determinant).out 0 2).mp (p070_l19 determinant)
  let transformation : p074_l22 K (fun _ : Fin n => X) K := ⟨determinant, continuous⟩
  simp only [rows]
  exact example_10_3_5 transformation x

abbrev DifferentialOfCoordinateDeterminant := @example_10_3_5_e

end
end Zorich.MathematicalAnalysis2.Chapter10
