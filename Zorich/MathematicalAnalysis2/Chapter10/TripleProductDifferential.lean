import Zorich.MathematicalAnalysis2.Chapter10.MultilinearDifferential
import Zorich.MathematicalAnalysis2.Chapter10.DeterminantNorm
import Mathlib.Tactic.FinCases

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ENNReal
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

-- Use the positively oriented coordinate basis. The scalar triple product
-- is the determinant with the three input vectors as rows.
def tripleBasis : OrthonormalBasis (Fin 3) ℝ E₃ := EuclideanSpace.basisFun _ _

def scalarTriple (u v w : E₃) : ℝ :=
  coordinateDeterminant tripleBasis.toBasis ![u, v, w]

private theorem threeRows (v : Fin 3 → E₃) :
    coordinateDeterminant tripleBasis.toBasis v = scalarTriple (v 0) (v 1) (v 2) := by
  apply congrArg (coordinateDeterminant tripleBasis.toBasis)
  funext i
  fin_cases i <;> rfl

-- PDF 83:36–37, correction. The first vector remains fixed in both
-- the second and the third terms of the general formula.
theorem example_10_3_5_d_corrected {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x : PiLp p (fun _ : Fin 3 => E₃)) :
    ∃ d : definition_10_3_1 Set.univ
        (fun u : PiLp p (fun _ : Fin 3 => E₃) => scalarTriple (u 0) (u 1) (u 2)) x ℝ,
      ∀ h : PiLp p (fun _ : Fin 3 => E₃),
        (differentialAt d).val h = scalarTriple (h 0) (x 1) (x 2) +
          scalarTriple (x 0) (h 1) (x 2) + scalarTriple (x 0) (x 1) (h 2) := by
  let determinant := determinantTransformation tripleBasis.toBasis
  have finite : definition_10_2_3 determinant < ∞ := by
    rw [example_10_2_8_prime_corrected]
    exact ENNReal.one_lt_top
  have continuous : Continuous determinant := ((proposition_10_2_1 _).out 0 2).mp finite
  let product : p074_l22 ℝ (fun _ : Fin 3 => E₃) ℝ := ⟨determinant, continuous⟩
  have same : (fun u : PiLp p (fun _ : Fin 3 => E₃) => scalarTriple (u 0) (u 1) (u 2)) =
      fun u => product.val u.ofLp := funext fun u => (threeRows u.ofLp).symm
  rw [same]
  obtain ⟨d, formula⟩ := example_10_3_5 product x
  refine ⟨d, fun h => ?_⟩
  apply (formula h).trans
  change (∑ i, coordinateDeterminant tripleBasis.toBasis
    (Function.update x.ofLp i (h i))) = _
  rw [Fin.sum_univ_three, threeRows, threeRows, threeRows]
  rfl

-- At the coordinate frame take the frame itself as the increment.
-- All three correct terms equal one, but the last two printed terms
-- have repeated rows and vanish.
theorem example_10_3_5_d_obstruction :
    ∃ (x h : PiLp 2 (fun _ : Fin 3 => E₃))
      (d : definition_10_3_1 Set.univ
        (fun u : PiLp 2 (fun _ : Fin 3 => E₃) => scalarTriple (u 0) (u 1) (u 2)) x ℝ),
      (differentialAt d).val h ≠ scalarTriple (h 0) (x 1) (x 2) +
        scalarTriple (x 1) (h 1) (x 2) + scalarTriple (x 1) (x 1) (h 2) := by
  let frame : PiLp 2 (fun _ : Fin 3 => E₃) := WithLp.toLp 2 tripleBasis.toBasis
  have unit : scalarTriple (frame 0) (frame 1) (frame 2) = 1 := by
    rw [← threeRows frame.ofLp, coordinateDeterminant_eq]
    exact tripleBasis.toBasis.det_self
  have repeated : scalarTriple (frame 1) (frame 1) (frame 2) = 0 := by
    rw [scalarTriple, coordinateDeterminant_eq]
    exact tripleBasis.toBasis.det.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  obtain ⟨d, formula⟩ := example_10_3_5_d_corrected frame
  refine ⟨frame, frame, d, ?_⟩
  rw [formula, unit, repeated]
  norm_num

abbrev DifferentialOfScalarTripleProduct := @example_10_3_5_d_corrected
abbrev RepeatedRowCounterexample := example_10_3_5_d_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
