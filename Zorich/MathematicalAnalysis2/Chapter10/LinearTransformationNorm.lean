import Zorich.MathematicalAnalysis2.Chapter10.UnitVectorNorm
import Mathlib.Algebra.BigOperators.Fin

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ENNReal

variable {K : Type*} [RCLike K] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace K X]
  [NormedAddCommGroup Y] [NormedSpace K Y] (A : X →ₗ[K] Y)

-- PDF 69:38–44. Use the one-variable identification of §10.2.1
-- to take the norm of A in exactly the sense of Definition 3.
def linearTransformationNorm : ℝ≥0∞ :=
  definition_10_2_3 ((p066_l23 K X Y).symm A)

theorem formula_10_26 :
    linearTransformationNorm A =
      (⨆ (x : X) (_ : x ≠ 0), ENNReal.ofReal (‖A x‖ / ‖x‖)) ∧
    (⨆ (x : X) (_ : x ≠ 0), ENNReal.ofReal (‖A x‖ / ‖x‖)) =
      ⨆ (e : X) (_ : ‖e‖ = 1), ENNReal.ofReal ‖A e‖ := by
  -- In (10.24) the product of input norms has only one factor.
  have ratio : linearTransformationNorm A =
      ⨆ (x : X) (_ : x ≠ 0), ENNReal.ofReal (‖A x‖ / ‖x‖) := by
    unfold linearTransformationNorm definition_10_2_3
    simp_rw [Fin.prod_univ_one]
    apply le_antisymm
    · exact iSup₂_le fun x nonzero => le_iSup₂_of_le (x 0) (nonzero 0) le_rfl
    exact iSup₂_le fun x nonzero =>
      le_iSup₂_of_le (fun _ => x) (fun _ => nonzero) le_rfl
  refine ⟨ratio, ?_⟩
  -- The unit tuples in (10.25) correspond to the unit vectors of X.
  obtain ⟨normalize,units⟩ := formula_10_25 ((p066_l23 K X Y).symm A)
  rw [← ratio, linearTransformationNorm, normalize, units]
  unfold unitOutputSup
  apply le_antisymm
  · exact iSup₂_le fun e unit => le_iSup₂_of_le (e 0) (unit 0) le_rfl
  exact iSup₂_le fun e unit => le_iSup₂_of_le (fun _ => e) (fun _ => unit) le_rfl

abbrev LinearNormOnUnitVectors := @formula_10_26

end
end Zorich.MathematicalAnalysis2.Chapter10
