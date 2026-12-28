import Zorich.MathematicalAnalysis2.Chapter10.DescentHorizontalCoordinate

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

-- PDF 110:55–59. Keep the printed coefficient 2/c² separate.
def printedDescentCoordinate (c b φ : ℝ) : ℝ :=
  2 / c ^ 2 * (2 * φ - Real.sin (2 * φ)) + b

theorem printedDescentFactor (c b φ : ℝ) :
    printedDescentCoordinate c b φ = 4 * descentPrimitive c φ + b := by
  simp only [printedDescentCoordinate, descentPrimitive, div_eq_mul_inv, mul_inv]
  ring

-- A concrete obstruction to the integration step. With c = 1
-- at φ = π/4, the prescribed derivative is one. The derivative
-- of the proposed expression is four for every additive constant.
theorem formula_10_90_obstruction (b : ℝ) :
    2 * Real.sin (Real.pi / 4) ^ 2 / (1 : ℝ) ^ 2 = 1 ∧
    HasDerivAt (printedDescentCoordinate 1 b) 4 (Real.pi / 4) ∧
    ¬ HasDerivAt (printedDescentCoordinate 1 b) 1 (Real.pi / 4) := by
  have value : 2 * Real.sin (Real.pi / 4) ^ 2 / (1 : ℝ) ^ 2 = 1 := by
    have identity := Real.cos_two_mul_eq_one_sub (Real.pi / 4)
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two] at identity
    rw [one_pow, div_one]
    linarith
  have actual : HasDerivAt (printedDescentCoordinate 1 b) 4 (Real.pi / 4) := by
    rw [show printedDescentCoordinate 1 b = fun φ => 4 * descentPrimitive 1 φ + b from
      funext (printedDescentFactor 1 b)]
    have derivative := ((descentPrimitiveDerivative 1 (Real.pi / 4)).const_mul 4).add_const b
    rw [value, mul_one] at derivative
    exact derivative
  exact ⟨value, actual, fun wrong => (by norm_num : (4 : ℝ) ≠ 1) (actual.unique wrong)⟩

-- Even changing the translation cannot repair the printed formula
-- for the same extremal. Subtraction at the endpoints would give
-- B − A = 4(B − A), contrary to their horizontal separation.
theorem printedDescentIncompatible {x₁ A B c : ℝ} {f : differentiableCurves 0 x₁}
    (down : 0 < x₁) (separate : A ≠ B) (fixed : f ∈ fixedEndpointCurves down.le A B)
    (correct : ∀ s ∈ arcInterval f,
      horizontalByArc f s = descentPrimitive c (descentAngle f s) + A) :
    ¬ ∃ b : ℝ, ∀ s ∈ arcInterval f,
      horizontalByArc f s = printedDescentCoordinate c b (descentAngle f s) := by
  rintro ⟨b, printed⟩
  have start : descentArc f 0 = 0 := intervalIntegral.integral_same
  have left : (0 : ℝ) ∈ Icc 0 x₁ := left_mem_Icc.mpr down.le
  have right : x₁ ∈ Icc 0 x₁ := right_mem_Icc.mpr down.le
  have positive := descentArcStrict f left right down
  rw [start] at positive
  have displacement (s : ℝ) (inside : s ∈ arcInterval f) :
      3 * horizontalByArc f s = 4 * A - b := by
    have wrong := printed s inside
    rw [printedDescentFactor] at wrong
    linarith [correct s inside]
  have first := displacement 0 (left_mem_Icc.mpr positive.le)
  have last := displacement (descentArc f x₁) (right_mem_Icc.mpr positive.le)
  have depthZero := depthByArcLeft f left
  rw [start] at depthZero
  rw [horizontalByArc, Function.comp_apply, depthZero, curveIntegrandAt _ left, fixed.1] at first
  rw [horizontalByArc, Function.comp_apply, depthByArcLeft f right, curveIntegrandAt _ right,
    fixed.2] at last
  exact separate (by linarith)

abbrev PrintedDescentDerivativeMismatch := @formula_10_90_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
