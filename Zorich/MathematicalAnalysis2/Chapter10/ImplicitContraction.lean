import Zorich.MathematicalAnalysis2.Chapter10.ImplicitDerivativeBound
import Zorich.MathematicalAnalysis2.Chapter10.FiniteIncrementTheorem
import Zorich.MathematicalAnalysis2.Chapter10.DifferentialContinuity

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Metric
open scoped ENNReal

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z]
variable {α β : ℝ} {F : X × Y → Z} {D : X × Y → (X × Y) →L[K] Z}

-- PDF 115:25–32. With y₁ = y₂ even the last strict comparison
-- alone fails, regardless of the function or the supremum.
theorem formula_10_97_obstruction (y : Y) (M : ℝ) :
    ¬ M * ‖y - y‖ < (1 / 2 : ℝ) * ‖y - y‖ := by simp

-- The real parameter describes the segment in both real and complex spaces.
private theorem segmentInZeroBall (K : Type*) [RCLike K] [NormedSpace K Y]
    {γ : ℝ} {y₁ y₂ : Y} (first : y₁ ∈ ball (0 : Y) γ) (second : y₂ ∈ ball (0 : Y) γ)
    (t : ℝ) (member : t ∈ Icc (0 : ℝ) 1) :
    segmentPoint K y₁ (y₂ - y₁) t ∈ ball (0 : Y) γ := by
  rw [mem_ball, dist_zero_right] at first second ⊢
  have point : segmentPoint K y₁ (y₂ - y₁) t =
      ((1 - t : ℝ) : K) • y₁ + (t : K) • y₂ := by
    rw [segmentPoint, smul_sub, RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
    abel
  rw [point]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
    abs_of_nonneg (sub_nonneg.mpr member.2), abs_of_nonneg member.1]
  have below := max_lt first second
  calc
    _ ≤ (1 - t) * max ‖y₁‖ ‖y₂‖ + t * max ‖y₁‖ ‖y₂‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr member.2))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) member.1)
    _ = max ‖y₁‖ ‖y₂‖ := by ring
    _ < γ := below

-- PDF 115:25–32. Leave room below 1/2 when choosing γ in
-- (10.96), since taking the supremum can lose strictness.
-- Apply (10.46) to gₓ on the segment joining y₁ and y₂.
theorem formula_10_97_corrected (data : ImplicitIterationData α β F D) :
    ∃ γ : ℝ, 0 < γ ∧ γ < min α β ∧
      ∀ x ∈ ball (0 : X) γ, ∀ y₁ ∈ ball (0 : Y) γ, ∀ y₂ ∈ ball (0 : Y) γ,
        ∃ d : ∀ t ∈ Ioo (0 : ℝ) 1, definition_10_3_1 (ball (0 : Y) β)
            (implicitIteration data x) (segmentPoint K y₁ (y₂ - y₁) t) K,
          segmentDerivativeSup d ≠ ∞ ∧
          ‖implicitIteration data x y₁ - implicitIteration data x y₂‖ ≤
            (segmentDerivativeSup d).toReal * ‖y₁ - y₂‖ ∧
          (segmentDerivativeSup d).toReal * ‖y₁ - y₂‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ ∧
          (y₁ ≠ y₂ → (segmentDerivativeSup d).toReal * ‖y₁ - y₂‖ <
            (1 / 2 : ℝ) * ‖y₁ - y₂‖) := by
  obtain ⟨γ, positive, smaller, bound⟩ := implicitDerivativeSmall data (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨left, right⟩ := lt_min_iff.mp smaller
  refine ⟨γ, positive, smaller, ?_⟩
  intro x hx y₁ first y₂ second
  have derivative := fun y (inside : y ∈ ball (0 : Y) β) =>
    (formula_10_95 data (ball_subset_ball left.le hx) inside).1
  have differentiable (y : Y) (inside : y ∈ ball (0 : Y) β) :
      definition_10_3_1 (ball (0 : Y) β) (implicitIteration data x) y K :=
    ⟨(derivative y inside).1, _, (derivative y inside).2⟩
  have continuous : ContinuousOn (implicitIteration data x) (ball (0 : Y) β) :=
    fun y inside => (p079_l24 (differentiable y inside)).continuousWithinAt
  have segment := segmentInZeroBall K first second
  have contained := fun t member => ball_subset_ball right.le (segment t member)
  let along := fun t (member : t ∈ Ioo (0 : ℝ) 1) =>
    differentiable _ (contained t (Ioo_subset_Icc_self member))
  have upper : segmentDerivativeSup along ≤ ENNReal.ofReal (1 / 4) := by
    apply iSup₂_le
    intro t member
    let z := segmentPoint K y₁ (y₂ - y₁) t
    have near : z ∈ ball (0 : Y) γ := segment t (Ioo_subset_Icc_self member)
    have same : differentialAt (along t member) =
        textbookOperator (implicitIterationDerivative data x z) :=
      (proposition_10_3_1 (along t member)).unique (differentialAt_spec (along t member))
        (derivative z (ball_subset_ball right.le near))
    rw [same, (formula_10_26 _).1]
    apply iSup₂_le
    intro v nonzero
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (norm_pos_iff.mpr nonzero)).mpr
    have small := (bound x hx z near).1.trans_lt (bound x hx z near).2
    exact ((implicitIterationDerivative data x z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right small.le (norm_nonneg _))
  have finite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top upper
  have below : (segmentDerivativeSup along).toReal < 1 / 2 := by
    apply lt_of_le_of_lt (ENNReal.toReal_mono ENNReal.ofReal_ne_top upper)
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  refine ⟨along, finite, ?_, mul_le_mul_of_nonneg_right below.le (norm_nonneg _), ?_⟩
  · have increment := theorem_10_4_1 isOpen_ball continuous contained along
    rw [add_sub_cancel, norm_sub_rev, norm_sub_rev y₂ y₁] at increment
    have estimate := ENNReal.toReal_mono (ENNReal.mul_ne_top finite ENNReal.ofReal_ne_top) increment
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_ofReal (norm_nonneg _)] at estimate
  · intro different
    exact mul_lt_mul_of_pos_right below (norm_pos_iff.mpr (sub_ne_zero.mpr different))

abbrev StrictContractionFailsAtCoincidentEndpoints := @formula_10_97_obstruction
abbrev ImplicitContractionEstimate := @formula_10_97_corrected

end
end Zorich.MathematicalAnalysis2.Chapter10
