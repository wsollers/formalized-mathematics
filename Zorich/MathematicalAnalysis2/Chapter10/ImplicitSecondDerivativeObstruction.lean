import Zorich.MathematicalAnalysis2.Chapter10.SecondImplicitDifferential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

-- PDF 118:37–56. In one dimension take F(x,y) = (1+x)(y-x).
-- The solution near zero is the identity. All partials below
-- are computed from F, with both directions equal to 1.
def diagonalEquation (x y : ℝ) := (1 + x) * (y - x)

def diagonalFirstPartial (x y : ℝ) := deriv (fun t => diagonalEquation t y) x
def diagonalSecondPartial (x y : ℝ) := deriv (diagonalEquation x) y

theorem diagonalFirstPartialValue (x y : ℝ) :
    diagonalFirstPartial x y = y - 1 - 2 * x := by
  have derivative := ((hasDerivAt_id' x).const_add 1).mul ((hasDerivAt_id' x).const_sub y)
  unfold diagonalFirstPartial diagonalEquation
  exact derivative.deriv.trans (by ring)

theorem diagonalSecondPartialValue (x y : ℝ) :
    diagonalSecondPartial x y = 1 + x := by
  have derivative := ((hasDerivAt_id' y).sub_const x).const_mul (1 + x)
  unfold diagonalSecondPartial diagonalEquation
  rw [derivative.deriv, mul_one]

-- The identity solves the equation locally and satisfies (10.101).
theorem diagonalImplicitGraph :
    ContDiff ℝ 2 (fun z : ℝ × ℝ => diagonalEquation z.1 z.2) ∧
    ∀ x ∈ Ioo (-1 : ℝ) 1, (∀ y, diagonalEquation x y = 0 ↔ y = x) ∧
      diagonalSecondPartial x x ≠ 0 ∧
      deriv (fun t : ℝ => t) x = -(diagonalSecondPartial x x)⁻¹ * diagonalFirstPartial x x := by
  constructor
  · unfold diagonalEquation
    fun_prop
  intro x inside
  have nonzero : 1 + x ≠ 0 := ne_of_gt (by linarith [inside.1])
  rw [diagonalSecondPartialValue, diagonalFirstPartialValue]
  refine ⟨fun y => ?_, nonzero, ?_⟩
  · simp [diagonalEquation, nonzero, sub_eq_zero]
  · rw [(hasDerivAt_id' x).deriv]
    field_simp
    ring

-- Fₓₓ = −2, Fₓᵧ = Fᵧₓ = 1 and Fᵧᵧ = 0. The middle
-- expression uses Fᵧᵧ where the derivative of Fₓ needs Fₓᵧ.
-- The final display juxtaposes the two terms instead of
-- subtracting them. Even as scalar multiplication it fails.
theorem p118_l37_obstruction :
    let f := fun t : ℝ => t
    let B := (diagonalSecondPartial 0 0)⁻¹
    let A := diagonalFirstPartial 0 0
    let xx := deriv (fun t => diagonalFirstPartial t 0) 0
    let xy := deriv (diagonalFirstPartial 0) 0
    let yx := deriv (fun t => diagonalSecondPartial t 0) 0
    let yy := deriv (diagonalSecondPartial 0) 0
    let L := deriv f 0
    let first := B * (yx + yy * L) * B * A
    let second := B * (xx + xy * L)
    deriv (deriv f) 0 = 0 ∧ first - B * (xx + yy * L) = 1 ∧
      first * second = 1 ∧ first - second = 0 := by
  have xx : deriv (fun t => diagonalFirstPartial t 0) 0 = -2 := by
    simp_rw [diagonalFirstPartialValue]
    simp
  have xy : deriv (diagonalFirstPartial 0) 0 = 1 := by
    have same : diagonalFirstPartial 0 = fun t => t - 1 := by
      ext t
      simp [diagonalFirstPartialValue]
    rw [same]
    exact ((hasDerivAt_id' (0 : ℝ)).sub_const 1).deriv
  have yx : deriv (fun t => diagonalSecondPartial t 0) 0 = 1 := by
    simp_rw [diagonalSecondPartialValue]
    exact ((hasDerivAt_id' (0 : ℝ)).const_add 1).deriv
  have yy : deriv (diagonalSecondPartial 0) 0 = 0 := by
    have same : diagonalSecondPartial 0 = fun _ => 1 := by
      ext t
      simp [diagonalSecondPartialValue]
    rw [same]
    simp
  have identity : deriv (fun t : ℝ => t) = fun _ => 1 :=
    funext fun t => (hasDerivAt_id' t).deriv
  dsimp only
  rw [identity, xx, xy, yx, yy, diagonalSecondPartialValue, diagonalFirstPartialValue]
  norm_num

abbrev IncorrectExpandedSecondDerivative := p118_l37_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
