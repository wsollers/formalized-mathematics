import Zorich.MathematicalAnalysis2.Chapter10.IntegralNormIncompleteness

namespace Zorich.MathematicalAnalysis2.Chapter10

-- PDF 65:22–24. Keep both norms on the same space of continuous
-- functions. The uniform Cauchy criterion gives a continuous limit
-- in Example 8. In Example 9 the ramps have no continuous limit.
theorem exercise_10_1_4_a (K : Type) [RCLike K] {a b p : ℝ} (ab : a < b) (hp : 1 ≤ p) :
    definition_10_1_1 K (formula_10_11 (K := K) (a := a) (b := b)) ∧
    definition_10_1_1 K (formula_10_12 (K := K) (a := a) (b := b) p) ∧
    definition_10_1_4 (p061_l38 K a b) ∧
    ¬ definition_10_1_4 (example_10_1_9 K ab hp) := by
  have uniformNorm := p061_l38 K a b
  have integralNorm := example_10_1_9 K ab hp
  have uniformComplete := example_10_1_8 K ab.le
  have integralIncomplete := p061_l50 K ab hp
  exact ⟨uniformNorm, integralNorm, uniformComplete, integralIncomplete⟩

abbrev FunctionSpaceCompleteness := @exercise_10_1_4_a

end Zorich.MathematicalAnalysis2.Chapter10
