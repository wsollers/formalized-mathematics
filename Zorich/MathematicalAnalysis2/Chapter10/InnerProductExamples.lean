import Zorich.MathematicalAnalysis2.Chapter10.HermitianForms
import Zorich.MathematicalAnalysis2.Chapter10.SequenceNorms
import Zorich.MathematicalAnalysis2.Chapter10.ContinuousProducts

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ComplexConjugate

variable {K : Type} [RCLike K]

abbrev SquareSequences (K : Type) [RCLike K] :=
  ↥(powerSequences K (show (1 : ℝ) ≤ 2 by norm_num))

private theorem squaresSummable (x : SquareSequences K) :
    Summable (fun i => ‖x.val i‖^2) := by
  simpa only [Real.rpow_two] using (show Summable (fun i => ‖x.val i‖^(2:ℝ)) from x.property)

-- PDF 63:7–14. Compare the absolute series term by term with half
-- the sum of the two convergent series of squares.
theorem p063_l07 (x y : SquareSequences K) :
    Summable (fun i => ‖x.val i * conj (y.val i)‖) ∧
    2 * (∑' i, ‖x.val i * conj (y.val i)‖) ≤
      (∑' i, ‖x.val i‖^2) + ∑' i, ‖y.val i‖^2 := by
  have sum := (squaresSummable x).add (squaresSummable y)
  have estimate (i) : ‖x.val i * conj (y.val i)‖ ≤
      (‖x.val i‖^2 + ‖y.val i‖^2) * (1/2) := by
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖x.val i‖ - ‖y.val i‖)]
  have finite := Summable.of_nonneg_of_le (fun i => norm_nonneg _) estimate
    (sum.mul_right (1/2))
  refine ⟨finite, ?_⟩
  have bound := finite.tsum_le_tsum estimate (sum.mul_right (1/2))
  rw [tsum_mul_right, (squaresSummable x).tsum_add (squaresSummable y)] at bound
  linarith

def p063_l03 (x y : SquareSequences K) := ∑' i, x.val i * conj (y.val i)

theorem example_10_1_11 (K : Type) [RCLike K] :
    definition_10_1_6 (p063_l03 (K := K)) := by
  have diagonal (x : SquareSequences K) : p063_l03 x x = ((∑' i, ‖x.val i‖^2 : ℝ) : K) := by
    simp only [p063_l03, RCLike.ofReal_tsum, RCLike.mul_conj, RCLike.ofReal_pow]
  refine ⟨⟨fun x y => ?_, fun c x y => ?_, fun x y z => ?_⟩, fun x => ?_, fun x => ?_⟩
  · simp only [p063_l03, RCLike.conj_tsum, map_mul, starRingEnd_self_apply, mul_comm]
  · change (∑' i, (c * x.val i) * conj (y.val i)) = _
    simp only [p063_l03, mul_assoc, tsum_mul_left]
  · change (∑' i, (x.val i + y.val i) * conj (z.val i)) = _
    simp only [add_mul]
    exact (p063_l07 x z).1.of_norm.tsum_add (p063_l07 y z).1.of_norm
  · rw [diagonal, RCLike.ofReal_re]
    exact tsum_nonneg fun _ => sq_nonneg _
  rw [diagonal, RCLike.ofReal_eq_zero]
  constructor
  · intro zero
    apply ((example_10_1_7 K (show (1 : ℝ) ≤ 2 by norm_num)).zero x).mp
    simp [formula_10_10, zero, Real.zero_rpow]
  rintro rfl
  change (∑' i, ‖(0 : ℕ → K) i‖^2) = 0
  simp

abbrev AbsoluteProductSeriesBound := @p063_l07
abbrev SequenceProduct := @p063_l03
abbrev InnerProductOfSequences := @example_10_1_11

end
end Zorich.MathematicalAnalysis2.Chapter10
