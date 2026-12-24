import Zorich.MathematicalAnalysis2.Chapter10.HermitianForms
import Zorich.MathematicalAnalysis2.Chapter10.ScalarCurves
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory
open scoped ComplexConjugate

variable {K : Type} [RCLike K] {a b : ℝ}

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

-- The diagonal is the integral of the squared magnitude, a
-- nonnegative real function even when the scalar field is complex.
private def squareValue (f : ScalarCurve K a b) : ℝ → ℝ :=
  Function.extend Subtype.val (fun x => ‖f x‖ ^ 2) 0

private theorem squareAt (f : ScalarCurve K a b) {t : ℝ} (inside : t ∈ Icc a b) :
    squareValue f t = ‖f ⟨t,inside⟩‖ ^ 2 :=
  Subtype.val_injective.extend_apply (fun x => ‖f x‖ ^ 2) 0 ⟨t,inside⟩

private theorem integralSquares (ab : a < b) (f : ScalarCurve K a b) :
    formula_10_15 f f = ((∫ t in a..b, squareValue f t : ℝ) : K) := by
  rw [formula_10_15, ← RCLike.intervalIntegral_ofReal]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le ab.le] at ht
  simp only [productAt _ _ ht, RCLike.mul_conj, squareAt f ht, RCLike.ofReal_pow]

-- PDF 65:29–30. A continuous nonnegative integrand of zero
-- integral vanishes even at the two endpoints.
private theorem integralSquaresZero (ab : a < b) (f : ScalarCurve K a b) :
    (∫ t in a..b, squareValue f t) = 0 ↔ f = 0 := by
  have continuous : ContinuousOn (squareValue f) (Icc a b) := by
    rw [continuousOn_iff_continuous_restrict]
    have same : (Icc a b).restrict (squareValue f) = fun x => ‖f x‖ ^ 2 :=
      funext fun x => squareAt f x.property
    rw [same]
    exact f.continuous.norm.pow 2
  have positive : 0 ≤ᵐ[volume.restrict (Ioc a b)] squareValue f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [squareAt f (Ioc_subset_Icc_self ht)]
    exact sq_nonneg _
  rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae ab.le positive
    (continuous.intervalIntegrable_of_Icc ab.le), restrict_Ioc_eq_restrict_Icc]
  constructor
  · intro almost
    have everywhere := Measure.eqOn_Icc_of_ae_eq volume ab.ne almost continuous continuousOn_const
    apply ContinuousMap.ext
    intro x
    have value : squareValue f x = 0 := everywhere x.property
    rw [squareAt f x.property] at value
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp value)
  rintro rfl
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp [squareAt _ ht]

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
    apply intervalIntegral.integral_nonneg ab.le
    intro t ht
    rw [squareAt f ht]
    exact sq_nonneg _
  rw [integralSquares ab, RCLike.ofReal_eq_zero]
  exact integralSquaresZero ab f

theorem exercise_10_1_5_a (n : ℕ) (K : Type) [RCLike K] (ab : a < b) :
    definition_10_1_6 (formula_10_13 (n := n)) ∧
    definition_10_1_6 (formula_10_14 (K := ℂ) (n := n)) ∧
    definition_10_1_6 (formula_10_15 (K := K) (a := a) (b := b)) :=
  ⟨realCoordinates n, example_10_1_10 ℂ n, example_10_1_12 K ab⟩

abbrev IntegralProduct := @formula_10_15
abbrev InnerProductOfContinuousFunctions := @example_10_1_12
abbrev CoordinateAndIntegralProducts := @exercise_10_1_5_a

end
end Zorich.MathematicalAnalysis2.Chapter10
