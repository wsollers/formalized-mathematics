import Mathlib.Analysis.Normed.Module.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10

-- PDF 59:21–28. Nonnegativity will follow from the three axioms.
structure definition_10_1_1 (K : Type*) [NormedField K] {X : Type*} [AddCommGroup X]
    [Module K X] (N : X → ℝ) : Prop where
  zero : ∀ x, N x = 0 ↔ x = 0
  homogeneous : ∀ (c : K) x, N (c • x) = ‖c‖ * N x
  triangle : ∀ x y, N (x+y) ≤ N x + N y

abbrev NormAxioms := definition_10_1_1

end Zorich.MathematicalAnalysis2.Chapter10
