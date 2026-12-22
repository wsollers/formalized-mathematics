import Mathlib.Analysis.Quaternion
import Mathlib.Tactic.Ring

noncomputable section
open scoped InnerProductSpace
namespace Gorodentsev.Algebra1.Chapter20

def p519_l11 (q : Quaternion ℝ) := q.re = 0
abbrev PureImaginary := @p519_l11

theorem p519_l24 (p q : Quaternion ℝ) : star (p * q) = star q * star p := star_mul p q
abbrev ConjugateProduct := @p519_l24

theorem p519_l27 (p q : Quaternion ℝ) : ⟪p, q⟫_ℝ = (p * star q).re := Quaternion.inner_def p q
abbrev EuclideanPairing := @p519_l27

theorem p519_l34 (p q : Quaternion ℝ) : ‖p * q‖ = ‖p‖ * ‖q‖ := norm_mul p q
abbrev MultiplicativeNorm := @p519_l34

theorem p520_l04 (q : Quaternion ℝ) : q * star q = ((‖q‖ ^ 2 : ℝ) : Quaternion ℝ) := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]
abbrev ConjugateNormSquare := @p520_l04

theorem p520_l10 (a b c d e f g h : ℝ) :
    (a^2 + b^2 + c^2 + d^2) * (e^2 + f^2 + g^2 + h^2) =
      (a*e - b*f - c*g - d*h)^2 + (a*f + b*e + c*h - d*g)^2 +
      (a*g + c*e + d*f - b*h)^2 + (a*h + d*e + b*g - c*f)^2 := by ring
abbrev FourSquares := @p520_l10

theorem p520_l31 {q : Quaternion ℝ} (h : q ≠ 0) : q⁻¹ * q = 1 ∧ q * q⁻¹ = 1 :=
  ⟨inv_mul_cancel₀ h, mul_inv_cancel₀ h⟩
abbrev TwoSidedInverse := @p520_l31

theorem p521_l30 (p q : Quaternion ℝ) : ⟪p, q⟫_ℝ = 0 ↔ PureImaginary (p * star q) := Iff.rfl
abbrev OrthogonalQuaternionProduct := @p521_l30

end Gorodentsev.Algebra1.Chapter20
