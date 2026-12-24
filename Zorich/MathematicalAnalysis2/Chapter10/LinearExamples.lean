import Zorich.MathematicalAnalysis2.Chapter10.SequenceOperator
import Zorich.MathematicalAnalysis2.Chapter10.EvaluationFunctional
import Zorich.MathematicalAnalysis2.Chapter10.IntegralOperator

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set

-- PDF 67:11. Each of Examples 1–4 satisfies the same two axioms.
-- The sequence space can use either scalar field. The other three
-- examples act on continuous real functions on the closed segment.
theorem p067_l11 :
    (∀ (K : Type) [Field K], definition_10_2_1 K (weightByPosition (K := K))) ∧
    (∀ (a b : ℝ) (x₀ : Icc a b), definition_10_2_1 ℝ (evaluateAtPoint x₀)) ∧
    (∀ a b : ℝ, a ≤ b → definition_10_2_1 ℝ
      (fun f : ScalarCurve ℝ a b => ∫ t in a..b, curveIntegrand f t)) ∧
    (∀ a b : ℝ, definition_10_2_1 ℝ (primitiveCurve (a := a) (b := b))) :=
  ⟨fun K _ => (example_10_2_1 K).1,
   fun _ _ x₀ => evaluationIsLinear x₀,
   fun _ _ ab => integralIsLinear (right_mem_Icc.mpr ab),
   primitiveIsLinear⟩

abbrev LinearityOfFirstFourExamples := p067_l11

end Zorich.MathematicalAnalysis2.Chapter10
