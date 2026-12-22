import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter11
open Module
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Curry the integration pairing with a compactly supported class. -/
def p454_l22 (pairing : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) : V →ₗ[ℝ] Dual ℝ W := pairing
abbrev DualityMap := @p454_l22

/-- Corollary 23 · Dimension consequence given the Poincaré isomorphism. -/
theorem p456_l11 (e : V ≃ₗ[ℝ] Dual ℝ W) : finrank ℝ V = finrank ℝ W :=
  e.finrank_eq.trans Subspace.dual_finrank_eq
abbrev DualityDimensions := @p456_l11

/-- The Thom class test given the restriction and integration maps for each fiber. -/
def p457_l19 {M : Type*} (integral : M → V →ₗ[ℝ] ℝ) (u : V) : Prop := ∀ p, integral p u = 1
abbrev FiberNormalization := @p457_l19

end Spivak.DifferentialGeometry1.Chapter11
