import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.ExtendedReals
import Mathlib.Analysis.Complex.Norm

/-! Chapter 1, Definitions 1.24–1.32 and Theorems 1.25–1.33; PDF 21–24. -/

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

noncomputable def definition_1_24 (a b : ℝ) : ℂ := ⟨a, b⟩
noncomputable abbrev ComplexOrderedPair := @definition_1_24

theorem complex_pair_equality (a b c d : ℝ) :
    (⟨a, b⟩ : ℂ) = ⟨c, d⟩ ↔ a = c ∧ b = d := Complex.ext_iff
abbrev ComplexPairEquality := @complex_pair_equality

theorem complex_pair_order (a b : ℝ) (h : a ≠ b) :
    (⟨a, b⟩ : ℂ) ≠ ⟨b, a⟩ := fun e => h (congrArg Complex.re e)
abbrev ComplexPairOrderMatters := @complex_pair_order

theorem complex_pair_add (a b c d : ℝ) :
    (⟨a, b⟩ : ℂ) + ⟨c, d⟩ = ⟨a + c, b + d⟩ := rfl
abbrev ComplexCoordinateAddition := @complex_pair_add

theorem complex_pair_mul (a b c d : ℝ) :
    (⟨a, b⟩ : ℂ) * ⟨c, d⟩ = ⟨a * c - b * d, a * d + b * c⟩ := rfl
abbrev ComplexCoordinateMultiplication := @complex_pair_mul

@[reducible] noncomputable def theorem_1_25 : Field ℂ := inferInstance
noncomputable abbrev ComplexNumbersFormAField := @theorem_1_25

theorem complex_field_identities : (0 : ℂ) = ⟨0, 0⟩ ∧ (1 : ℂ) = ⟨1, 0⟩ := ⟨rfl, rfl⟩
abbrev ComplexFieldIdentities := @complex_field_identities

theorem complex_pair_neg (a b : ℝ) : -(⟨a, b⟩ : ℂ) = ⟨-a, -b⟩ := rfl
abbrev ComplexCoordinateNegation := @complex_pair_neg

theorem complex_inverse_denominator {z : ℂ} (hz : z ≠ 0) :
    0 < z.re ^ 2 + z.im ^ 2 := by
  simpa [Complex.normSq_apply, pow_two] using Complex.normSq_pos.mpr hz
abbrev ComplexInverseDenominatorPositive := @complex_inverse_denominator

theorem complex_pair_inverse (a b : ℝ) :
    (⟨a, b⟩ : ℂ)⁻¹ = ⟨a / (a ^ 2 + b ^ 2), -b / (a ^ 2 + b ^ 2)⟩ := by
  apply Complex.ext <;> simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pow_two]
abbrev ComplexCoordinateInverse := @complex_pair_inverse

theorem complex_inverse_product {z : ℂ} (hz : z ≠ 0) : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
abbrev ComplexInverseProduct := @complex_inverse_product

theorem theorem_1_26 (a b : ℝ) :
    (⟨a, 0⟩ : ℂ) + ⟨b, 0⟩ = ⟨a + b, 0⟩ ∧
    (⟨a, 0⟩ : ℂ) * ⟨b, 0⟩ = ⟨a * b, 0⟩ := by
  constructor <;> apply Complex.ext <;> simp
abbrev RealPairArithmetic := @theorem_1_26

noncomputable def real_complex_embedding : ℝ →+* ℂ := Complex.ofRealHom
noncomputable abbrev RealComplexFieldEmbedding := @real_complex_embedding

theorem real_complex_embedding_injective : Function.Injective real_complex_embedding :=
  Complex.ofReal_injective
abbrev RealComplexEmbeddingInjective := @real_complex_embedding_injective

def definition_1_27 : ℂ := Complex.I
abbrev ImaginaryUnit := @definition_1_27

theorem imaginary_unit_pair : definition_1_27 = (⟨0, 1⟩ : ℂ) := rfl
abbrev ImaginaryUnitCoordinates := @imaginary_unit_pair

theorem theorem_1_28 : Complex.I ^ 2 = -1 := Complex.I_sq
abbrev ImaginaryUnitSquared := @theorem_1_28

theorem theorem_1_29 (a b : ℝ) : (⟨a, b⟩ : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I := by
  apply Complex.ext <;> simp
abbrev ComplexPairCartesianForm := @theorem_1_29

noncomputable def definition_1_30 (z : ℂ) : ℂ := starRingEnd ℂ z
noncomputable abbrev ComplexConjugate := @definition_1_30

theorem complex_conjugate_coordinates (a b : ℝ) :
    starRingEnd ℂ (⟨a, b⟩ : ℂ) = (a : ℂ) - (b : ℂ) * Complex.I := by
  apply Complex.ext <;> simp
abbrev ComplexConjugateCartesianForm := @complex_conjugate_coordinates

def complex_real_part (z : ℂ) : ℝ := z.re
abbrev ComplexRealPart := @complex_real_part

def complex_imaginary_part (z : ℂ) : ℝ := z.im
abbrev ComplexImaginaryPart := @complex_imaginary_part

theorem theorem_1_31a (z w : ℂ) :
    starRingEnd ℂ (z + w) = starRingEnd ℂ z + starRingEnd ℂ w := map_add _ _ _
abbrev ConjugateOfSum := @theorem_1_31a

theorem theorem_1_31b (z w : ℂ) :
    starRingEnd ℂ (z * w) = starRingEnd ℂ z * starRingEnd ℂ w := map_mul _ _ _
abbrev ConjugateOfProduct := @theorem_1_31b

theorem theorem_1_31c (z : ℂ) :
    z + starRingEnd ℂ z = 2 * (z.re : ℂ) ∧
    z - starRingEnd ℂ z = 2 * Complex.I * (z.im : ℂ) := by
  constructor <;> apply Complex.ext <;> simp <;> ring
abbrev ConjugateSumAndDifference := @theorem_1_31c

theorem complex_conjugate_product (z : ℂ) :
    z * starRingEnd ℂ z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
  simpa [Complex.normSq_apply, pow_two] using Complex.mul_conj z
abbrev ConjugateProductCoordinates := @complex_conjugate_product

theorem theorem_1_31d (z : ℂ) :
    (z * starRingEnd ℂ z).im = 0 ∧
    (0 < (z * starRingEnd ℂ z).re ↔ z ≠ 0) := by
  rw [Complex.mul_conj]
  exact ⟨rfl, Complex.normSq_pos⟩
abbrev ConjugateProductRealAndPositive := @theorem_1_31d

noncomputable def definition_1_32 (z : ℂ) : ℝ := Real.sqrt (z * starRingEnd ℂ z).re
noncomputable abbrev ComplexAbsoluteValue := @definition_1_32

theorem complex_absolute_value_eq_norm (z : ℂ) : definition_1_32 z = ‖z‖ := by
  simp [definition_1_32, Complex.mul_conj, Complex.norm_def]
abbrev ComplexAbsoluteValueIsNorm := @complex_absolute_value_eq_norm

theorem complex_absolute_value_unique (z : ℂ) :
    ∃! r : ℝ, 0 ≤ r ∧ r ^ 2 = (z * starRingEnd ℂ z).re := by
  rw [Complex.mul_conj]
  refine ⟨‖z‖, ⟨norm_nonneg _, Complex.sq_norm z⟩, ?_⟩
  intro r hr
  change 0 ≤ r ∧ r ^ 2 = Complex.normSq z at hr
  nlinarith [norm_nonneg z, Complex.sq_norm z]
abbrev ComplexAbsoluteValueExistsUnique := @complex_absolute_value_unique

theorem real_conjugate (x : ℝ) : starRingEnd ℂ (x : ℂ) = x := Complex.conj_ofReal x
abbrev RealNumbersEqualTheirConjugates := @real_conjugate

theorem real_complex_absolute_value (x : ℝ) :
    ‖(x : ℂ)‖ = Real.sqrt (x ^ 2) ∧
    (0 ≤ x → ‖(x : ℂ)‖ = x) ∧ (x < 0 → ‖(x : ℂ)‖ = -x) := by
  simp only [Complex.norm_real, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  exact ⟨trivial, abs_of_nonneg, fun h => abs_of_neg h⟩
abbrev ComplexAbsoluteValueOfReal := @real_complex_absolute_value

theorem theorem_1_33a (z : ℂ) : (0 < ‖z‖ ↔ z ≠ 0) ∧ ‖(0 : ℂ)‖ = 0 :=
  ⟨norm_pos_iff, norm_zero⟩
abbrev ComplexAbsoluteValuePositive := @theorem_1_33a

theorem theorem_1_33b (z : ℂ) : ‖starRingEnd ℂ z‖ = ‖z‖ := Complex.norm_conj z
abbrev ConjugationPreservesAbsoluteValue := @theorem_1_33b

theorem theorem_1_33c (z w : ℂ) : ‖z * w‖ = ‖z‖ * ‖w‖ := norm_mul z w
abbrev ComplexAbsoluteValueMultiplicative := @theorem_1_33c

theorem theorem_1_33d (z : ℂ) : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
abbrev RealPartAbsoluteValueBound := @theorem_1_33d

theorem theorem_1_33e (z w : ℂ) : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le z w
abbrev ComplexTriangleInequality := @theorem_1_33e

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

