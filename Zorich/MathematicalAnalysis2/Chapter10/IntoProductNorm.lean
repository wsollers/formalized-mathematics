import Zorich.MathematicalAnalysis2.Chapter10.MapsIntoProducts
import Zorich.MathematicalAnalysis2.Chapter10.FromProductNorm

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ENNReal

variable {K : Type*} [RCLike K] {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
  {n : ℕ} {Y : Fin n → Type*}
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace K (Y i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (A : X →ₗ[K] PiLp p Y)

-- Retain the component maps from Example 10 for every product norm.
def productComponent (i : Fin n) : X →ₗ[K] Y i :=
  let tuple := (WithLp.linearEquiv p K (∀ j, Y j)).toLinearMap.comp A
  outputComponent (A := tuple) (K := K) ⟨map_add tuple, map_smul tuple⟩ i

-- The upper estimate in (10.8) follows by decomposing the output
-- into its coordinate vectors as in (10.20).
include K in
private theorem productNormSumBound (y : PiLp p Y) : ‖y‖ ≤ ∑ i, ‖y i‖ := by
  have decompose : y = ∑ i, PiLp.single p i (y i) := by
    apply (WithLp.linearEquiv p K (∀ i, Y i)).injective
    rw [map_sum]
    exact formula_10_20 y.ofLp
  calc
    ‖y‖ = ‖∑ i, PiLp.single p i (y i)‖ := congrArg norm decompose
    _ ≤ ∑ i, ‖PiLp.single p i (y i)‖ := norm_sum_le _ _
    _ = _ := by simp only [PiLp.norm_single]

-- PDF 72:31–33. The product norm dominates each component
-- and is at most the sum of the component norms.
theorem example_10_2_10_prime :
    (∀ i, linearTransformationNorm (productComponent A i) ≤ linearTransformationNorm A) ∧
    linearTransformationNorm A ≤ ∑ i, linearTransformationNorm (productComponent A i) := by
  constructor
  · intro i
    apply linearNormFromEstimate
    intro x
    exact (ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (A x) i)).trans (linearImageEstimate A x)
  apply linearNormFromEstimate
  intro x
  refine (ENNReal.ofReal_le_ofReal (productNormSumBound (K := K) (A x))).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => linearImageEstimate (productComponent A i) x

abbrev NormOfMapIntoProduct := @example_10_2_10_prime

end
end Zorich.MathematicalAnalysis2.Chapter10
