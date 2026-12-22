import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Real.Basic

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter20

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

abbrev p552_l42 (X : L) := LieAlgebra.ad ℝ L X
abbrev AdjointEndomorphism := @p552_l42

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem proposition_20_25 (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    ∃ ρ : L →ₗ⁅ℝ⁆ Module.End ℝ L, ∀ X Y, ρ X Y = ⁅X, Y⁆ :=
  ⟨LieAlgebra.ad ℝ L, fun _ _ => rfl⟩
abbrev AdjointRepresentation := @proposition_20_25

theorem exercise_20_26 (X Y : L) (a b : ℝ) :
    p552_l42 (a • X + b • Y) = a • p552_l42 X + b • p552_l42 Y ∧
    p552_l42 ⁅X, Y⁆ = (p552_l42 X).comp (p552_l42 Y) - (p552_l42 Y).comp (p552_l42 X) := by
  constructor
  · apply LinearMap.ext
    intro Z
    change ⁅a • X + b • Y, Z⁆ = a • ⁅X, Z⁆ + b • ⁅Y, Z⁆
    rw [add_lie, smul_lie, smul_lie]
  · apply LinearMap.ext
    intro Z
    exact lie_lie X Y Z
abbrev AdjointCommutator := @exercise_20_26

end Lee.IntroductionToSmoothManifolds.Chapter20
