import Mathlib.Algebra.Lie.Basic
import Mathlib.Data.Real.Basic

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter08

variable {L K : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing K] [LieAlgebra ℝ K]

theorem p208_l07 (a b : ℝ) (X Y Z : L) :
    ⁅a • X + b • Y, Z⁆ = a • ⁅X, Z⁆ + b • ⁅Y, Z⁆ ∧
    ⁅Z, a • X + b • Y⁆ = a • ⁅Z, X⁆ + b • ⁅Z, Y⁆ := by
  simp only [add_lie, smul_lie, lie_add, lie_smul, and_self]
abbrev BracketBilinear := @p208_l07

theorem p208_l10 (X Y : L) : ⁅X, Y⁆ = -⁅Y, X⁆ := (lie_skew X Y).symm
abbrev BracketSkew := @p208_l10

theorem p208_l12 (X Y Z : L) : ⁅X, ⁅Y, Z⁆⁆ + ⁅Y, ⁅Z, X⁆⁆ + ⁅Z, ⁅X, Y⁆⁆ = 0 :=
  lie_jacobi X Y Z
abbrev CyclicJacobi := @p208_l12

theorem exercise_8_34 (F : L →ₗ⁅ℝ⁆ K) :
    (∀ x y : L, x ∈ LinearMap.ker F.toLinearMap → y ∈ LinearMap.ker F.toLinearMap →
      ⁅x, y⁆ ∈ LinearMap.ker F.toLinearMap) ∧
    (∀ x y : K, x ∈ LinearMap.range F.toLinearMap → y ∈ LinearMap.range F.toLinearMap →
      ⁅x, y⁆ ∈ LinearMap.range F.toLinearMap) := by
  constructor
  · intro x y hx hy
    change F x = 0 at hx
    change F y = 0 at hy
    change F ⁅x, y⁆ = 0
    rw [F.map_lie, hx, hy, lie_zero]
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨⁅x, y⁆, F.map_lie x y⟩
abbrev KernelAndImageBracketClosed := @exercise_8_34

end Lee.IntroductionToSmoothManifolds.Chapter08
