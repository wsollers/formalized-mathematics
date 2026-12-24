import Zorich.MathematicalAnalysis2.Chapter10.CauchyBunyakovskii
import Zorich.MathematicalAnalysis2.Chapter10.Norms

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ComplexConjugate
open Zorich.MathematicalAnalysis2.Chapter09

variable {K : Type} [RCLike K] {X : Type*} [AddCommGroup X] [Module K X]
  {B : X → X → K}

-- PDF 64:3–8. Use the real diagonal for the natural norm.
def formula_10_18 (B : X → X → K) (x : X) := √(diagonal B x)

def p064_l06 (B : X → X → K) (x y : X) := formula_10_18 B (x-y)

-- PDF 64:12–18. Apply nondegeneracy, then homogeneity in both variables.
theorem p064_l12 (inner : definition_10_1_6 B) (x : X) :
    formula_10_18 B x = 0 ↔ x = 0 :=
  (Real.sqrt_eq_zero (inner.nonnegative x)).trans (diagonalZero inner x)

theorem p064_l16 (inner : definition_10_1_6 B) (z : K) (x : X) :
    formula_10_18 B (z • x) = ‖z‖ * formula_10_18 B x := by
  have scale : diagonal B (z • x) = ‖z‖ ^ 2 * diagonal B x := by
    unfold diagonal
    rw [inner.homogeneous, p062_l20 inner.form, ← mul_assoc, RCLike.mul_conj,
      ← RCLike.ofReal_pow, RCLike.re_ofReal_mul]
  unfold formula_10_18
  rw [scale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

-- PDF 64:24–30. The sum of the two mixed terms is real and bounded
-- above by twice the absolute value of the inner product.
theorem p064_l26 (inner : definition_10_1_6 B) (x y : X) :
    B x y + B y x = 2 * (RCLike.re (B x y) : K) ∧
    2 * RCLike.re (B x y) ≤ 2 * ‖B x y‖ := by
  constructor
  · rw [inner.hermitian y x, RCLike.add_conj]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (RCLike.abs_re_le_norm _)) (by norm_num)

theorem p064_l24 (inner : definition_10_1_6 B) (x y : X) :
    RCLike.re (B x y + B y x) ≤ 2 * √(diagonal B x * diagonal B y) := by
  have bound := Real.sqrt_le_sqrt (formula_10_16 inner x y)
  rw [Real.sqrt_sq (norm_nonneg _)] at bound
  rw [map_add, inner.hermitian y x, RCLike.conj_re, ← two_mul]
  exact (p064_l26 inner x y).2.trans (by gcongr)

theorem p064_l19 (inner : definition_10_1_6 B) (x y : X) :
    formula_10_18 B (x+y) ≤ formula_10_18 B x + formula_10_18 B y := by
  have expansion : diagonal B (x+y) =
      diagonal B x + RCLike.re (B x y + B y x) + diagonal B y := by
    unfold diagonal
    rw [inner.additive, p062_l25 inner.form, p062_l25 inner.form]
    simp only [map_add]
    ring
  have mixed := p064_l24 inner x y
  have hx : 0 ≤ diagonal B x := inner.nonnegative x
  have hy : 0 ≤ diagonal B y := inner.nonnegative y
  rw [Real.sqrt_mul hx] at mixed
  unfold formula_10_18
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [expansion, add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  linarith

theorem p064_l09 (inner : definition_10_1_6 B) : definition_10_1_1 K (formula_10_18 B) :=
  ⟨p064_l12 inner, p064_l16 inner, p064_l19 inner⟩

theorem p064_l08 (inner : definition_10_1_6 B) : definition_9_1_1 (p064_l06 B) :=
  p060_l12 (p064_l09 inner)

-- PDF 64:31–35. Use the terminology of this edition, in which
-- Hilbert and pre-Hilbert refer to the infinite-dimensional cases.
def p064_l31 {V : Type*} [AddCommGroup V] [Module ℝ V] (A : V → V → ℝ) :=
  definition_10_1_6 A ∧ FiniteDimensional ℝ V

def p064_l32 {V : Type*} [AddCommGroup V] [Module ℂ V] (A : V → V → ℂ) :=
  definition_10_1_6 A ∧ FiniteDimensional ℂ V

def p064_l33 (inner : definition_10_1_6 B) :=
  ¬FiniteDimensional K X ∧ definition_10_1_4 (p064_l09 inner)

def p064_l35 (inner : definition_10_1_6 B) :=
  ¬FiniteDimensional K X ∧ ¬definition_10_1_4 (p064_l09 inner)

abbrev NaturalNorm := @formula_10_18
abbrev NaturalMetric := @p064_l06
abbrev NaturalMetricAxioms := @p064_l08
abbrev NaturalNormAxioms := @p064_l09
abbrev NaturalNormZero := @p064_l12
abbrev NaturalNormHomogeneity := @p064_l16
abbrev NaturalNormTriangle := @p064_l19
abbrev MixedTermsBound := @p064_l24
abbrev SumOfConjugateTerms := @p064_l26
abbrev EuclideanVectorSpace := @p064_l31
abbrev UnitaryVectorSpace := @p064_l32
abbrev HilbertVectorSpace := @p064_l33
abbrev PreHilbertVectorSpace := @p064_l35

end
end Zorich.MathematicalAnalysis2.Chapter10
