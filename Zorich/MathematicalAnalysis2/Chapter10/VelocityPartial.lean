import Zorich.MathematicalAnalysis2.Chapter10.FunctionalVariation
import Zorich.MathematicalAnalysis2.Chapter10.ContinuousStagesOnAxes
import Zorich.MathematicalAnalysis2.Chapter10.EvaluationAtVector

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter DifferentialTarget

def velocityPartial (L : LagrangianPoint → ℝ) (z : LagrangianPoint) : ℝ :=
  lagrangianPartial L z 2

-- PDF 108:17–25. If L belongs to C² then its third partial
-- belongs to C¹. Evaluate the first differential on (0,0,1),
-- a fixed continuous linear operation by §10.5.
theorem velocityPartialRegular {L : LagrangianPoint → ℝ}
    (smooth : continuousOrder ℝ univ L 2) :
    definition_10_4_1 ℝ univ L ∧ definition_10_4_1 ℝ univ (velocityPartial L) := by
  have stages := (continuousOrder_iff_stages isOpen_univ 2).mp smooth
  have first := (firstContinuousStage isOpen_univ).mp
    (stages.lower (show 1 ≤ 2 by decide))
  refine ⟨first, (firstContinuousStage isOpen_univ).mp ?_⟩
  obtain ⟨d, _⟩ := first
  rw [continuousStages] at stages
  obtain ⟨D, tangent, regular⟩ := stages
  let e : LagrangianPoint := WithLp.toLp 2 ![0, 0, 1]
  apply (regular.postcompose isOpen_univ (evaluationOperator ℝ ℝ e)).congr isOpen_univ
  intro z _
  change (D z).val e = _
  rw [(proposition_10_3_1 (d.2 z (mem_univ _))).unique
    (tangent z (mem_univ _)) (differentialAt_spec (d.2 z (mem_univ _))),
    lagrangianDerivative_apply d, Fin.sum_univ_three]
  change _ * (0 : ℝ) + _ * 0 + lagrangianPartial L z 2 * 1 = velocityPartial L z
  rw [mul_zero, mul_zero, zero_add, zero_add, mul_one]
  rfl

-- Read the textbook remainder estimate as the derivative
-- needed to compose with a curve on a closed interval.
theorem lagrangianDerivative {G : LagrangianPoint → ℝ}
    (d : differentiableOnOpenSet ℝ univ G) (z : LagrangianPoint) :
    HasFDerivAt G (⟨(differentialAt (d.2 z (mem_univ _))).val,
      (differentialAt (d.2 z (mem_univ _))).property⟩ : LagrangianPoint →L[ℝ] ℝ) z := by
  obtain ⟨inside, α, expansion⟩ := differentialAt_spec (d.2 z (mem_univ _))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply (remainderLittleONhds inside expansion).congr' _ EventuallyEq.rfl
  filter_upwards with h
  exact ((congrArg (fun t => t - (differentialAt (d.2 z (mem_univ _))).val h)
    (expansion.1 h (mem_univ _))).trans (add_sub_cancel_left _ _)).symm

end
end Zorich.MathematicalAnalysis2.Chapter10
