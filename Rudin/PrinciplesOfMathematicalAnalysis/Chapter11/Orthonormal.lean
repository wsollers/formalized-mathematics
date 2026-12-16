import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Projection
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Density
import Mathlib.Analysis.InnerProductSpace.l2Space

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section
open MeasureTheory
open scoped ComplexConjugate ENNReal NNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}
open scoped InnerProductSpace
local notation "Q" => definition_11_34
local notation "N" => definition_11_34_norm
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {v : ι → E}

def definition_11_39 [DecidableEq ι] (μ : Measure X) (v : ι → Lp ℂ 2 μ) :=
  ∀ i j, (∫ x, v j x * conj (v i x) ∂μ) = if i = j then 1 else 0
noncomputable abbrev IntegralOrthonormal := @definition_11_39

theorem definition_11_39_coeff (v f : Lp ℂ 2 μ) :
    ⟪v,f⟫_ℂ = ∫ x, f x * conj (v x) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply]
noncomputable abbrev IntegralFourierCoefficient := @definition_11_39_coeff

theorem definition_11_39_iff [DecidableEq ι] (v : ι → Lp ℂ 2 μ) :
    definition_11_39 μ v ↔ Orthonormal ℂ v := by
  simp only [definition_11_39,orthonormal_iff_ite,definition_11_39_coeff]
noncomputable abbrev OrthonormalBridge := @definition_11_39_iff

theorem definition_11_39_bessel (h : Orthonormal ℂ v) (f : E) :
    Summable (fun i => ‖⟪v i,f⟫_ℂ‖^2) ∧
    (∑' i, ‖⟪v i,f⟫_ℂ‖^2) ≤ ‖f‖^2 :=
  ⟨h.inner_products_summable f,h.tsum_inner_products_le f⟩
noncomputable abbrev LeastSquaresBessel := @definition_11_39_bessel

theorem definition_11_39_best (h : Orthonormal ℂ v) (f : E) (s : Finset ι) (c : ι → ℂ) :
    ‖f - ∑ i ∈ s, ⟪v i,f⟫_ℂ • v i‖ ≤ ‖f - ∑ i ∈ s, c i • v i‖ ∧
    (‖f - ∑ i ∈ s, ⟪v i,f⟫_ℂ • v i‖ = ‖f - ∑ i ∈ s, c i • v i‖ ↔
      ∀ i ∈ s, c i = ⟪v i,f⟫_ℂ) := by
  have t := Chapter08.theorem_8_11 h f s c
  exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp t.1,
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).symm.trans t.2⟩
noncomputable abbrev UniqueLeastSquares := @definition_11_39_best

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
