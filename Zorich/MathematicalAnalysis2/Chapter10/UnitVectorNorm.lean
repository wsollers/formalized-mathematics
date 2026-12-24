import Zorich.MathematicalAnalysis2.Chapter10.TransformationNorm
import Mathlib.Analysis.RCLike.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ENNReal

variable {K : Type*} [RCLike K] {n : ℕ} {X : Fin n → Type*} {Y : Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y]

-- PDF 69:25–37. Divide each vector by its own norm. Embed the
-- real divisor into the scalar field, which may also be complex.
def normalizeInputs (K : Type*) [RCLike K] [∀ i, NormedSpace K (X i)]
    (x : ∀ i, X i) (i : Fin n) : X i :=
  (‖x i‖ : K)⁻¹ • x i

variable (A : multilinearTransformations K X Y)

-- Pull all n scalar factors out by multilinearity.
theorem normalizedValue (x : ∀ i, X i) :
    ‖A (normalizeInputs K x)‖ = ‖A x‖ / ∏ i, ‖x i‖ := by
  unfold normalizeInputs
  rw [A.map_smul_univ, norm_smul, norm_prod]
  simp only [norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
    Finset.prod_inv_distrib, div_eq_inv_mul]

def normalizedOutputSup : ℝ≥0∞ :=
  ⨆ (x : ∀ i, X i) (_ : ∀ i, x i ≠ 0), ENNReal.ofReal ‖A (normalizeInputs K x)‖

def unitOutputSup : ℝ≥0∞ :=
  ⨆ (e : ∀ i, X i) (_ : ∀ i, ‖e i‖ = 1), ENNReal.ofReal ‖A e‖

-- Every normalized nonzero tuple is a tuple of unit vectors.
-- Conversely each unit tuple is fixed by normalization.
theorem formula_10_25 :
    definition_10_2_3 A = normalizedOutputSup A ∧
    normalizedOutputSup A = unitOutputSup A := by
  constructor
  · unfold normalizedOutputSup definition_10_2_3
    simp_rw [normalizedValue]
  apply le_antisymm
  · refine iSup₂_le fun x nonzero => ?_
    have unit (i : Fin n) : ‖normalizeInputs K x i‖ = 1 := by
      rw [normalizeInputs, norm_smul, norm_inv, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nonzero i))]
    exact le_iSup₂_of_le (normalizeInputs K x) unit le_rfl
  refine iSup₂_le fun e unit => ?_
  have nonzero (i : Fin n) : e i ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
  have fixed : normalizeInputs K e = e := by
    funext i
    rw [normalizeInputs, unit, RCLike.ofReal_one, inv_one, one_smul]
  refine le_iSup₂_of_le e nonzero ?_
  rw [fixed]

abbrev TransformationNormOnUnitVectors := @formula_10_25

end
end Zorich.MathematicalAnalysis2.Chapter10
