import Zorich.MathematicalAnalysis2.Chapter10.DirectionalPostcomposition
import Zorich.MathematicalAnalysis2.Chapter10.LinearContinuityCriterion

namespace Zorich.MathematicalAnalysis2.Chapter10
open Filter Topology DifferentialTarget

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {U : Set X} {f : X → Y} {x h : X}

-- PDF 103:8–9. Details of (10.64). On the open domain both
-- values of the composite may be taken from any representative.
-- Linearity brings the entire error under L, then (10.28) bounds it.
theorem directionalCompositeLimit (L : continuousLinearSubspace ℝ Y Z)
    {v : Y} (derivative : definition_10_5_2 U f x h v)
    {g : X → Z} (agrees : Set.EqOn g (L.val ∘ f) U) :
    definition_10_5_2 U g x h (L.val v) := by
  obtain ⟨domain, point, limit⟩ := derivative
  refine ⟨domain, point, Metric.tendsto_nhds.mpr ?_⟩
  intro ε positive
  -- Adding one to the bound includes the zero operator.
  have margin : 0 < ‖L‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have near := Metric.tendsto_nhds.mp limit (ε / (‖L‖ + 1)) (div_pos positive margin)
  filter_upwards [smallVectorStepsInDomain domain point h, near] with t shifted close
  let quotient := t⁻¹ • (f (x + t • h) - f x)
  have error : t⁻¹ • (g (x + t • h) - g x) - L.val v = L.val (quotient - v) := by
    unfold quotient
    rw [agrees shifted, agrees point, map_sub, map_smul, map_sub]
    rfl
  have finite := (finiteLinearNorm_iff_continuous L.val).mpr L.property
  rw [dist_eq_norm, error]
  rw [dist_eq_norm] at close
  calc
    ‖L.val (quotient - v)‖ ≤ ‖L‖ * ‖quotient - v‖ := formula_10_28 L.val finite _
    _ ≤ (‖L‖ + 1) * ‖quotient - v‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ < ε := by rw [mul_comm]; exact (lt_div_iff₀ margin).mp close

-- The limit exists for the composite and uniqueness identifies
-- its value. Under parallel translation the same equality is an
-- equality of vectors attached at L(f(x)).
theorem exercise_10_5_1 (L : continuousLinearSubspace ℝ Y Z)
    (existsLimit : ∃ v, definition_10_5_2 U f x h v) :
    ∃ imageLimit : ∃ w, definition_10_5_2 U (L.val ∘ f) x h w,
      vectorDerivative imageLimit = L.val (vectorDerivative existsLimit) ∧
      attachVector ℝ Z (L.val (f x)) (vectorDerivative imageLimit) =
        (attachedLinearMap (f x) (L.val (f x)) L).val
          (attachVector ℝ Y (f x) (vectorDerivative existsLimit)) := by
  have image := directionalCompositeLimit L (vectorDerivative_spec existsLimit)
    (Set.eqOn_refl _ _)
  have imageLimit : ∃ w, definition_10_5_2 U (L.val ∘ f) x h w := ⟨_, image⟩
  have value := uniqueVectorDerivative (vectorDerivative_spec imageLimit) image
  refine ⟨imageLimit, value, ?_⟩
  rw [value]
  rfl

abbrev DirectionalDerivativeCompositionWithNormEstimate := @exercise_10_5_1

end Zorich.MathematicalAnalysis2.Chapter10
