import Zorich.MathematicalAnalysis2.Chapter10.HermitianForms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ComplexConjugate

variable {K : Type} [RCLike K] {X : Type*} [AddCommGroup X] [Module K X]
  {B : X → X → K}

theorem definition_10_1_6.form (inner : definition_10_1_6 B) : definition_10_1_5 B :=
  inner.1

def diagonal (B : X → X → K) (x : X) := RCLike.re (B x x)

private theorem realDiagonal (form : definition_10_1_5 B) (x : X) :
    (diagonal B x : K) = B x x := p062_l31 form x

-- PDF 63:28–30. Write out the quadratic expression in the scalar z.
theorem p063_l30 (form : definition_10_1_5 B) (x y : X) (z : K) :
    B (x + z • y) (x + z • y) =
      B x x + B x y * conj z + conj (B x y) * z + B y y * z * conj z := by
  rw [form.additive, form.homogeneous, p062_l25 form, p062_l25 form,
    p062_l20 form, p062_l20 form, form.hermitian y x]
  ring

-- PDF 63:31–44. Choose z = -b/c. Multiplication by c leaves
-- precisely the difference of the two sides of the inequality.
theorem p063_l31 (form : definition_10_1_5 B) (x y : X) (positive : 0 < diagonal B y) :
    diagonal B (x + (-(B x y) / B y y) • y) * diagonal B y =
      diagonal B x * diagonal B y - ‖B x y‖^2 := by
  have nonzero : B y y ≠ 0 := by
    rw [← realDiagonal form, Ne, RCLike.ofReal_eq_zero]
    exact positive.ne'
  apply RCLike.ofReal_injective (K := K)
  rw [RCLike.ofReal_mul, realDiagonal form, realDiagonal form, RCLike.ofReal_sub,
    RCLike.ofReal_mul, realDiagonal form, realDiagonal form, RCLike.ofReal_pow,
    ← RCLike.mul_conj, p063_l30 form, RCLike.conj_div, map_neg, ← form.hermitian y y]
  field_simp
  ring

-- PDF 63:46–47. With both diagonals zero, substitute z = -b
-- directly in the quadratic expression, before dividing by c.
theorem p063_l46 (form : definition_10_1_5 B) (nonneg : p062_l32 B) (x y : X)
    (hx : diagonal B x = 0) (hy : diagonal B y = 0) : B x y = 0 := by
  have zeroX : B x x = 0 := by rw [← realDiagonal form, hx, RCLike.ofReal_zero]
  have zeroY : B y y = 0 := by rw [← realDiagonal form, hy, RCLike.ofReal_zero]
  have estimate := nonneg (x + (-(B x y)) • y)
  have identity : B (x + (-(B x y)) • y) (x + (-(B x y)) • y) =
      ((-(‖B x y‖^2) - ‖B x y‖^2 : ℝ) : K) := by
    rw [p063_l30 form, zeroX, zeroY, map_neg, RCLike.ofReal_sub, RCLike.ofReal_neg,
      RCLike.ofReal_pow, ← RCLike.mul_conj]
    ring
  rw [identity, RCLike.ofReal_re] at estimate
  exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖B x y‖])

theorem formula_10_17 (form : definition_10_1_5 B) (nonneg : p062_l32 B) (x y : X) :
    0 ≤ diagonal B x * diagonal B y - ‖B x y‖^2 := by
  have positiveCase (u v : X) (positive : 0 < diagonal B v) :
      0 ≤ diagonal B u * diagonal B v - ‖B u v‖^2 := by
    rw [← p063_l31 form u v positive]
    exact mul_nonneg (nonneg _) positive.le
  rcases (show 0 ≤ diagonal B y from nonneg y).eq_or_lt with hy | hy
  · rcases (show 0 ≤ diagonal B x from nonneg x).eq_or_lt with hx | hx
    · rw [p063_l46 form nonneg x y hx.symm hy.symm, ← hx, norm_zero]
      simp
    rw [mul_comm, form.hermitian x y, RCLike.norm_conj]
    exact positiveCase y x hx
  exact positiveCase x y hy

theorem formula_10_16 (inner : definition_10_1_6 B) (x y : X) :
    ‖B x y‖^2 ≤ diagonal B x * diagonal B y :=
  sub_nonneg.mp (formula_10_17 inner.form inner.nonnegative x y)

-- Collinearity includes both possible directions, even for zero vectors.
def collinearVectors (K : Type) [RCLike K] {V : Type*} [AddCommGroup V] [Module K V]
    (x y : V) := (∃ c : K, x = c • y) ∨ (∃ c : K, y = c • x)

theorem diagonalZero (inner : definition_10_1_6 B) (x : X) : diagonal B x = 0 ↔ x = 0 := by
  rw [← RCLike.ofReal_eq_zero (K := K), realDiagonal inner.form,
    inner.nondegenerate]

-- PDF 63:48–51. For independent vectors, the minimizing combination
-- is nonzero and hence has strictly positive diagonal.
theorem p063_l48 (inner : definition_10_1_6 B) (x y : X) (h : ¬collinearVectors K x y) :
    ‖B x y‖^2 < diagonal B x * diagonal B y := by
  have positive (u : X) (hu : u ≠ 0) : 0 < diagonal B u :=
    lt_of_le_of_ne (inner.nonnegative u) fun e => hu ((diagonalZero inner u).mp e.symm)
  have hy := positive y fun e => h (.inr ⟨0, by rw [zero_smul, e]⟩)
  apply sub_pos.mp
  rw [← p063_l31 inner.form x y hy]
  refine mul_pos (positive _ ?_) hy
  intro zero
  exact h (.inl ⟨-(-(B x y) / B y y), by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left zero⟩)

private theorem multipleEquality (form : definition_10_1_5 B) (y : X) (z : K) :
    ‖B (z • y) y‖^2 = diagonal B (z • y) * diagonal B y := by
  apply RCLike.ofReal_injective (K := K)
  rw [RCLike.ofReal_pow, ← RCLike.mul_conj, RCLike.ofReal_mul, realDiagonal form,
    realDiagonal form, form.homogeneous, form.homogeneous, p062_l20 form,
    map_mul, ← form.hermitian y y]
  ring

theorem p063_l27 (inner : definition_10_1_6 B) (x y : X) :
    ‖B x y‖^2 = diagonal B x * diagonal B y ↔ collinearVectors K x y := by
  constructor
  · intro equality
    by_contra independent
    exact (p063_l48 inner x y independent).ne equality
  rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
  · exact multipleEquality inner.form y z
  rw [inner.hermitian x, RCLike.norm_conj, mul_comm]
  exact multipleEquality inner.form x z

abbrev HermitianQuadraticExpansion := @p063_l30
abbrev MinimizingCoefficient := @p063_l31
abbrev ZeroDiagonalPairing := @p063_l46
abbrev NonnegativeHermitianDeterminant := @formula_10_17
abbrev CauchyBunyakovskii := @formula_10_16
abbrev StrictCauchyBunyakovskii := @p063_l48
abbrev CauchyBunyakovskiiEquality := @p063_l27

end
end Zorich.MathematicalAnalysis2.Chapter10
