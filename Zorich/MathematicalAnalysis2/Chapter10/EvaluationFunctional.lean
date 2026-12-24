import Zorich.MathematicalAnalysis2.Chapter10.ScalarCurves
import Zorich.MathematicalAnalysis2.Chapter10.FunctionalsAndOperators

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set

variable {a b : ℝ}

-- PDF 66:44–46. Keep the point fixed while the function varies.
noncomputable def evaluateAtPoint (x₀ : Icc a b) (f : ScalarCurve ℝ a b) : ℝ := f x₀

-- Both operations on continuous functions are pointwise.
theorem evaluationIsLinear (x₀ : Icc a b) :
    definition_10_2_1 ℝ (evaluateAtPoint x₀) where
  additive f g := ContinuousMap.add_apply f g x₀
  homogeneous c f := ContinuousMap.smul_apply c f x₀

theorem example_10_2_2 (x₀ : Icc a b) :
    ∃! A : linearFunctionals ℝ (ScalarCurve ℝ a b), ∀ f, A f = f x₀ := by
  obtain ⟨A,formula,unique⟩ := linearTransformation_iff_unique_map.mp (evaluationIsLinear x₀)
  exact ⟨A, fun f => congrFun formula f, fun B agrees => unique B (funext agrees)⟩

abbrev PointEvaluationFunctional := @example_10_2_2

end Zorich.MathematicalAnalysis2.Chapter10
