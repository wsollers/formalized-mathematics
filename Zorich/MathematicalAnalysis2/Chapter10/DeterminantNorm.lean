import Zorich.MathematicalAnalysis2.Chapter10.DeterminantFunctional
import Zorich.MathematicalAnalysis2.Chapter10.UnitVectorNorm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.NormNum

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- The coordinate matrix of Example 8 has vectors as rows.
-- Transposing to the column convention preserves its determinant.
theorem coordinateDeterminant_eq (basis : Module.Basis (Fin n) ℝ E) (v : Fin n → E) :
    coordinateDeterminant basis v = basis.det v := by
  unfold coordinateDeterminant
  rw [← Matrix.det_transpose, Module.Basis.det_apply]
  rfl

variable (orthonormal : OrthonormalBasis (Fin n) ℝ E)

-- PDF 71:41–50. The absolute value in orthonormal coordinates
-- is the volume of the parallelepiped spanned by the vectors.
theorem determinantVolume [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (v : Fin n → E) :
    volume (parallelepiped v) = ENNReal.ofReal |coordinateDeterminant orthonormal.toBasis v| := by
  letI : Fact (Module.finrank ℝ E = n) :=
    ⟨by rw [Module.finrank_eq_card_basis orthonormal.toBasis, Fintype.card_fin]⟩
  let orientation := orthonormal.toBasis.orientation
  rw [← orientation.measure_eq_volume, AlternatingMap.measure_parallelepiped,
    orientation.volumeForm_robust orthonormal rfl, coordinateDeterminant_eq]

-- With the lengths fixed, orthogonal vectors maximize this volume.
theorem determinantLengthBound (v : Fin n → E) :
    |orthonormal.toBasis.det v| ≤ ∏ i, ‖v i‖ ∧
    (Pairwise (fun i j => ⟪v i, v j⟫_ℝ = 0) →
      |orthonormal.toBasis.det v| = ∏ i, ‖v i‖) := by
  letI : Fact (Module.finrank ℝ E = n) :=
    ⟨by rw [Module.finrank_eq_card_basis orthonormal.toBasis, Fintype.card_fin]⟩
  let orientation := orthonormal.toBasis.orientation
  rw [← orientation.volumeForm_robust orthonormal rfl]
  exact ⟨orientation.abs_volumeForm_apply_le v,
    fun orthogonal => orientation.abs_volumeForm_apply_of_pairwise_orthogonal orthogonal⟩

def determinantTransformation (basis : Module.Basis (Fin n) ℝ E) :=
  (example_10_2_8 basis).toMultilinearMap

-- Example 8 allowed an arbitrary basis. Its coordinate determinant
-- differs from the oriented volume by a fixed change of basis factor.
theorem determinantNormInBasis (basis : Module.Basis (Fin n) ℝ E) :
    definition_10_2_3 (determinantTransformation basis) =
      ENNReal.ofReal |basis.det orthonormal| := by
  let A := determinantTransformation basis
  rw [(formula_10_25 A).1.trans (formula_10_25 A).2]
  unfold unitOutputSup
  apply le_antisymm
  · apply iSup₂_le
    intro v unit
    apply ENNReal.ofReal_le_ofReal
    change ‖coordinateDeterminant basis v‖ ≤ _
    have scale : basis.det v = basis.det orthonormal * orthonormal.toBasis.det v :=
      DFunLike.congr_fun (basis.det.eq_smul_basis_det orthonormal.toBasis) v
    have bound := (determinantLengthBound orthonormal v).1
    simp only [unit, Finset.prod_const_one] at bound
    rw [Real.norm_eq_abs, coordinateDeterminant_eq, scale, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) bound
  -- The orthonormal basis itself is a tuple of unit vectors.
  refine le_iSup₂_of_le (fun i => orthonormal i) orthonormal.orthonormal.1 ?_
  change _ ≤ ENNReal.ofReal ‖coordinateDeterminant basis orthonormal‖
  rw [Real.norm_eq_abs, coordinateDeterminant_eq]

theorem example_10_2_8_prime_corrected :
    definition_10_2_3 (determinantTransformation orthonormal.toBasis) = 1 := by
  rw [determinantNormInBasis orthonormal]
  change ENNReal.ofReal |orthonormal.toBasis.det orthonormal.toBasis| = 1
  rw [Module.Basis.det_self, abs_one, ENNReal.ofReal_one]

-- In one dimension a basis vector of length two halves every coordinate.
theorem example_10_2_8_prime_obstruction :
    ∃ basis : Module.Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)),
      definition_10_2_3 (determinantTransformation basis) ≠ 1 := by
  let unit := EuclideanSpace.basisFun (Fin 1) ℝ
  let twice : ℝˣ := Units.mk0 2 (by norm_num)
  refine ⟨twice • unit.toBasis, ?_⟩
  rw [determinantNormInBasis unit, Module.Basis.smul_det]
  have scaled : twice⁻¹ • (fun i => unit i) = fun i => (2 : ℝ)⁻¹ • unit.toBasis i := rfl
  rw [scaled, AlternatingMap.map_smul_univ _ (fun _ => (2 : ℝ)⁻¹) unit.toBasis,
    Module.Basis.det_self, Fin.prod_univ_one, smul_eq_mul, mul_one]
  intro equality
  have realEquality := congrArg ENNReal.toReal equality
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_one] at realEquality
  norm_num at realEquality

abbrev OrthonormalDeterminantNorm := @example_10_2_8_prime_corrected
abbrev ScaledBasisCounterexample := example_10_2_8_prime_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
