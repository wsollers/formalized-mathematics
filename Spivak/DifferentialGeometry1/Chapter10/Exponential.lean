import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter10
variable {G : Type*} [Group G]

/-- Algebraic law for a real one-parameter subgroup. -/
def p399_l02 (φ : ℝ → G) := ∀ s t, φ (s + t) = φ s * φ t
abbrev OneParameterLaw := @p399_l02

/-- Time zero is the identity. -/
theorem p399_l11 {φ : ℝ → G} (h : OneParameterLaw φ) : φ 0 = 1 := by
  exact mul_left_cancel (a := φ 0) (by rw [← h, zero_add, mul_one])
abbrev ParameterZero := @p399_l11

/-- The inverse element corresponds to negative time. -/
theorem p399_l08 {φ : ℝ → G} (h : OneParameterLaw φ) (t : ℝ) : φ (-t) = (φ t)⁻¹ := by
  apply mul_left_cancel (a := φ t)
  rw [← h, add_neg_cancel, ParameterZero h, mul_inv_cancel]
abbrev ParameterNegation := @p399_l08

/-- Exponentials of scalar multiples satisfy the group law. -/
theorem p399_l12 (a s t : ℝ) : Real.exp ((s + t) * a) = Real.exp (s * a) * Real.exp (t * a) := by
  rw [add_mul, Real.exp_add]
abbrev ScalarExponential := @p399_l12

/-- Exponential addition in a complete normed algebra for commuting arguments. -/
theorem p400_l02 {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A] {x y : A} (h : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y := NormedSpace.exp_add_of_commute h
abbrev CommutingExponentials := @p400_l02

end Spivak.DifferentialGeometry1.Chapter10
