import Zorich.MathematicalAnalysis2.Chapter10.HermitianForms
import Zorich.MathematicalAnalysis2.Chapter10.SequenceNorms
import Zorich.MathematicalAnalysis2.Chapter10.FunctionNorms
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory
open scoped ComplexConjugate
open Zorich.MathematicalAnalysis2.Chapter09
open Zorich.MathematicalAnalysis1.Chapter06

variable {K : Type} [RCLike K] {a b : ℝ}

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

-- PDF 63:15–21. Extend the integrand by zero outside the closed
-- segment. Its restriction is the continuous pointwise product.
def productValue (f g : ScalarCurve K a b) : ℝ → K :=
  Function.extend Subtype.val (fun x => f x * conj (g x)) 0

theorem productAt (f g : ScalarCurve K a b) {t : ℝ} (inside : t ∈ Icc a b) :
    productValue f g t = f ⟨t, inside⟩ * conj (g ⟨t, inside⟩) :=
  Subtype.val_injective.extend_apply (fun x => f x * conj (g x)) 0 ⟨t,inside⟩

private theorem productIntegrable (ab : a < b) (f g : ScalarCurve K a b) :
    IntervalIntegrable (productValue f g) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc ab.le
  rw [continuousOn_iff_continuous_restrict]
  have same : (Icc a b).restrict (productValue f g) = fun x => f x * conj (g x) :=
    funext fun x => productAt f g x.property
  rw [same]
  exact f.continuous.mul (continuous_star.comp g.continuous)

def formula_10_15 (f g : ScalarCurve K a b) := ∫ t in a..b, productValue f g t

private theorem integralSquares (ab : a < b) (f : ScalarCurve K a b) :
    formula_10_15 f f = ((formula_10_12 2 f ^ 2 : ℝ) : K) := by
  unfold formula_10_12 powerMean formula_10_15
  rw [one_div, ← Real.rpow_two, Real.rpow_inv_rpow
    (intervalIntegral.integral_nonneg ab.le fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    (by norm_num)]
  rw [intervalIntegral.integral_of_le ab.le, intervalIntegral.integral_of_le ab.le,
    ← integral_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have inside := Ioc_subset_Icc_self ht
  dsimp only
  rw [productAt _ _ inside, RCLike.mul_conj, magnitudeValue _ _ inside,
    abs_of_nonneg (norm_nonneg _), Real.rpow_two, RCLike.ofReal_pow]

theorem example_10_1_12 (K : Type) [RCLike K] (ab : a < b) :
    definition_10_1_6 (formula_10_15 (K := K) (a := a) (b := b)) := by
  refine ⟨⟨fun f g => ?_, fun c f g => ?_, fun f g h => ?_⟩, fun f => ?_, fun f => ?_⟩
  · unfold formula_10_15
    rw [intervalIntegral.integral_of_le ab.le, intervalIntegral.integral_of_le ab.le,
      ← integral_conj]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have inside := Ioc_subset_Icc_self ht
    simp only [productAt _ _ inside, map_mul, starRingEnd_self_apply, mul_comm]
  · unfold formula_10_15
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ab.le] at ht
    simp only [productAt _ _ ht, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
  · unfold formula_10_15
    rw [← intervalIntegral.integral_add (productIntegrable ab f h) (productIntegrable ab g h)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ab.le] at ht
    simp only [productAt _ _ ht, ContinuousMap.add_apply, add_mul]
  · rw [integralSquares ab, RCLike.ofReal_re]
    exact sq_nonneg _
  rw [integralSquares ab, RCLike.ofReal_eq_zero, sq_eq_zero_iff]
  exact (example_10_1_9 K ab (show (1 : ℝ) ≤ 2 by norm_num)).zero f

abbrev AbsoluteProductSeriesBound := @p063_l07
abbrev SequenceProduct := @p063_l03
abbrev InnerProductOfSequences := @example_10_1_11
abbrev IntegralProduct := @formula_10_15
abbrev InnerProductOfContinuousFunctions := @example_10_1_12

end
end Zorich.MathematicalAnalysis2.Chapter10
