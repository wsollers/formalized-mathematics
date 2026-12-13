import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Problems 1.11.1–2: the field operations in real coordinates. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter01

theorem exercise_1_11_1 (a b c d : ℝ) :
    Complex.equivRealProd.symm (a, b) = Complex.mk a b ∧
    Complex.mk a b + Complex.mk c d = Complex.mk (a + c) (b + d) ∧
    Complex.mk a b * Complex.mk c d = Complex.mk (a * c - b * d) (a * d + c * b) := by
  refine ⟨rfl, rfl, Complex.ext rfl ?_⟩
  change a * d + b * c = a * d + c * b
  rw [mul_comm b c]

abbrev ComplexPairOperations := exercise_1_11_1

theorem exercise_1_11_1_a : IsField ℂ := by
  exact Field.toIsField ℂ

abbrev ComplexPairsFormAField := exercise_1_11_1_a

theorem exercise_1_11_1_b : (0 : ℂ) = Complex.mk 0 0 ∧ (1 : ℂ) = Complex.mk 1 0 := by
  exact ⟨rfl, rfl⟩

abbrev ComplexPairIdentities := exercise_1_11_1_b

theorem exercise_1_11_1_c (a b : ℝ) :
    -Complex.mk a b = Complex.mk (-a) (-b) ∧
    (Complex.mk a b ≠ 0 →
      (Complex.mk a b)⁻¹ = Complex.mk (a / (a ^ 2 + b ^ 2)) (-b / (a ^ 2 + b ^ 2)) ∧
      Complex.mk a b * (Complex.mk a b)⁻¹ = 1) ∧
    ¬∃ z : ℂ, 0 * z = 1 := by
  refine ⟨rfl, fun h => ⟨?_, mul_inv_cancel₀ h⟩, ?_⟩
  · apply Complex.ext <;> simp [Complex.normSq_mk, sq]
  · simp

abbrev ComplexPairInverses := exercise_1_11_1_c

theorem exercise_1_11_1_d (a b : ℝ) :
    Complex.mk a b ^ 2 = Complex.mk 1 0 ↔
      (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) := by
  change Complex.mk a b ^ 2 = (1 : ℂ) ↔ _
  rw [sq_eq_one_iff]
  simp [Complex.ext_iff]

abbrev ComplexPairSquareRootsOfOne := exercise_1_11_1_d

theorem exercise_1_11_1_e :
    ∃ S : Subfield ℂ, ∃ f : ℝ ≃+* S, ∀ x : ℝ, (f x : ℂ) = Complex.mk x 0 := by
  exact ⟨Complex.ofRealHom.fieldRange, Complex.ofRealHom.rangeRestrictFieldEquiv,
    fun _ => rfl⟩

abbrev RealSubfieldOfComplexPairs := exercise_1_11_1_e

theorem exercise_1_11_1_f :
    ∃ i : ℂ, i ^ 2 = -1 ∧ ∀ z : ℂ, ∃ x y : ℝ, z = (x : ℂ) + i * (y : ℂ) := by
  refine ⟨Complex.I, Complex.I_sq, fun z => ⟨z.re, z.im, ?_⟩⟩
  rw [mul_comm Complex.I, Complex.re_add_im]

abbrev ComplexCoordinatesWithImaginaryUnit := exercise_1_11_1_f

theorem exercise_1_11_1_g :
    (∀ x : ℝ, x ^ 2 + x + 1 ≠ 0) ∧
    ∃ u v : ℂ, u ≠ v ∧ ∀ z : ℂ, z ^ 2 + z + 1 = 0 ↔ z = u ∨ z = v := by
  constructor
  · intro x h
    nlinarith [sq_nonneg (2 * x + 1)]
  · let s : ℂ := (Real.sqrt 3 : ℂ) * Complex.I
    have hs : discrim (1 : ℂ) 1 1 = s * s := by
      rw [← sq s]
      dsimp only [s]
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
        Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      norm_num [discrim]
    refine ⟨(-1 + s) / 2, (-1 - s) / 2, ?_, ?_⟩
    · intro heq
      have h := (div_left_inj' (show (2 : ℂ) ≠ 0 by norm_num)).mp heq
      rw [sub_eq_add_neg] at h
      have hz : s = 0 := CharZero.eq_neg_self_iff.mp (add_left_cancel h)
      rw [hz] at hs
      norm_num [discrim] at hs
    · intro z
      simpa only [one_mul, mul_one, sq] using quadratic_eq_zero_iff one_ne_zero hs z

abbrev ThirdRootsQuadraticRealAndComplex := exercise_1_11_1_g

theorem exercise_1_11_2 [LinearOrder ℂ] : ¬IsStrictOrderedRing ℂ := by
  intro h
  letI : IsStrictOrderedRing ℂ := h
  have hn := sq_nonneg Complex.I
  rw [Complex.I_sq] at hn
  exact (not_le_of_gt neg_one_lt_zero) hn

abbrev NoCompatibleComplexFieldOrder := @exercise_1_11_2

end Bruckner.ElementaryRealAnalysis.Chapter01
