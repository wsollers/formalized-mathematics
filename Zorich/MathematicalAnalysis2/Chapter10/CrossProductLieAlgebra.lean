import Zorich.MathematicalAnalysis2.Chapter10.BilinearCrossProduct
import Mathlib.Geometry.Manifold.Algebra.Monoid

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

open scoped ContDiff

-- PDF 89:14–15. Exercise 5 asks for continuity of the group operation.
def p089_l14 (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  Continuous (fun p : G × G => p.1 * p.2)

-- PDF 89:16–17. Supply a manifold model to give meaning to analytic
-- multiplication. The book points ahead to §15.2 for the full definition.
def p089_l16 {K E H : Type*} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] [TopologicalSpace H] (model : ModelWithCorners K E H)
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace H G] : Prop :=
  p089_l14 G ∧ ContMDiffMul model ω G

-- PDF 89:18–20. Use the separate linearity conditions from §10.2
-- and the left-nested cyclic form of the Jacobi identity.
def p089_l18 (K : Type*) [Field K] {X : Type*} [AddCommGroup X] [Module K X]
    (bracket : X → X → X) : Prop :=
  bilinearTransformation K (fun v : Fin 2 → X => bracket (v 0) (v 1)) ∧
  (∀ a b, bracket a b = -bracket b a) ∧
  (∀ a b c, bracket (bracket a b) c + bracket (bracket b c) a +
    bracket (bracket c a) b = 0)

-- PDF 89:23–25. For LA₁, Example 7 already supplies bilinearity.
-- In each coordinate the terms of the cyclic sum cancel in pairs.
theorem p089_l23 : p089_l18 ℝ (fun a b : Fin 3 → ℝ => crossProduct a b) := by
  refine ⟨example_10_2_7, ?_, ?_⟩
  · intro a b
    funext i
    fin_cases i <;> simp [cross_apply] <;> ring
  · intro a b c
    funext i
    fin_cases i <;> simp [cross_apply] <;> ring

abbrev ContinuousGroupOperation := @p089_l14
abbrev AnalyticGroupOperation := @p089_l16
abbrev LieAlgebraBracket := @p089_l18
abbrev CrossProductLieAlgebra := p089_l23

end
end Zorich.MathematicalAnalysis2.Chapter10
