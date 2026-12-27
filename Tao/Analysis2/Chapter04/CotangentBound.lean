import Tao.Analysis2.Chapter04.SineNearZero
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! PDF 103, Lemma 4.7.3. On an interval of positive arguments
without sine zeros, cotangent has derivative at most −1. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

def cotangent (x : ℝ) := Real.cos x / Real.sin x

/-- The contradiction hypothesis guarantees both signs on the positive half-line. -/
lemma cotangentPositive (noRoot : ∀ t : ℝ, 0 < t → Real.sin t ≠ 0) {x : ℝ}
    (positive : 0 < x) : 0 < cotangent x := by
  have cosine := p103_l33 noRoot x positive
  have sine := p103_l37 positive (fun t inside => noRoot t inside.1)
  exact div_pos cosine sine

theorem p103_l41 {x : ℝ} (nonzero : Real.sin x ≠ 0) :
    HasDerivAt cotangent (-1 / Real.sin x ^ 2) x ∧ -1 / Real.sin x ^ 2 ≤ -1 := by
  obtain ⟨sineDerivative, cosineDerivative⟩ := theorem_4_7_2_b x
  have unitCircle := (theorem_4_7_2_a x).1
  constructor
  · have numerator : -Real.sin x * Real.sin x - Real.cos x * Real.cos x = -1 := by
      calc
        _ = -(Real.sin x ^ 2 + Real.cos x ^ 2) := by ring
        _ = -1 := by rw [unitCircle]
    apply (cosineDerivative.fun_div sineDerivative nonzero).congr_deriv
    rw [numerator]
  · have sineBound : Real.sin x ^ 2 ≤ 1 := by
      exact (le_add_of_nonneg_right (sq_nonneg (Real.cos x))).trans_eq unitCircle
    rw [div_le_iff₀ (sq_pos_of_ne_zero nonzero), neg_one_mul]
    exact neg_le_neg sineBound

abbrev CotangentDerivativeBound := @p103_l41

end

end Tao.Analysis2.Chapter04
