import Tao.Analysis2.Chapter04.ComplexConjugation

/-! Definition 4.6.10 and Lemma 4.6.11 (PDF 98–99). Exercise 4.6.6
bounds the real mixed term before adding the two squares. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Complex
open scoped ComplexConjugate

theorem definition_4_6_10 (z : ℂ) : ‖z‖ = Real.sqrt (z.re^2 + z.im^2) := by
  rw [Complex.norm_def,normSq_apply,sq,sq]

abbrev ComplexAbsoluteValue := definition_4_6_10

theorem p098_l46 (x : ℝ) : ‖(x:ℂ)‖ = |x| := by
  rw [definition_4_6_10,ofReal_re,ofReal_im,zero_pow (by decide : 2 ≠ 0),add_zero,
    Real.sqrt_sq_eq_abs]

abbrev AbsoluteValueExtendsReal := p098_l46

theorem complexSquare (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [definition_4_6_10,Real.sq_sqrt (by positivity)]

theorem lemma_4_6_11_zero (z : ℂ) : 0 ≤ ‖z‖ ∧ (‖z‖ = 0 ↔ z = 0) := by
  refine ⟨by rw [definition_4_6_10]; exact Real.sqrt_nonneg _,⟨?_,?_⟩⟩
  · intro h
    have hs := complexSquare z
    rw [h] at hs
    apply Complex.ext <;> simp only [zero_re,zero_im] <;>
      nlinarith [sq_nonneg z.re,sq_nonneg z.im]
  · rintro rfl
    simp

abbrev ComplexAbsoluteValueZero := lemma_4_6_11_zero

theorem lemma_4_6_11_square (z : ℂ) :
    z * conj z = ((‖z‖^2:ℝ):ℂ) ∧ ‖z‖ = Real.sqrt (z * conj z).re := by
  have h : z * conj z = ((‖z‖^2:ℝ):ℂ) := by
    rw [complexSquare]
    apply Complex.ext <;> simp only [mul_re,mul_im,conj_re,conj_im,ofReal_re,ofReal_im] <;> ring
  exact ⟨h,by rw [h,ofReal_re,Real.sqrt_sq (lemma_4_6_11_zero z).1]⟩

abbrev ModulusByConjugateProduct := lemma_4_6_11_square

theorem lemma_4_6_11_mul (z w : ℂ) :
    ‖z*w‖ = ‖z‖ * ‖w‖ ∧ ‖conj z‖ = ‖z‖ := by
  constructor
  · apply (pow_left_inj₀ (norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp
    apply Complex.ofReal_injective
    rw [← (lemma_4_6_11_square _).1,mul_pow,ofReal_mul,← (lemma_4_6_11_square _).1,
      ← (lemma_4_6_11_square _).1,(lemma_4_6_9 z w).2.2.1]
    ring
  · rw [definition_4_6_10,definition_4_6_10 z,conj_re,conj_im,neg_sq]

abbrev ModulusProductAndConjugate := lemma_4_6_11_mul

theorem lemma_4_6_11_parts (z : ℂ) :
    (-‖z‖ ≤ z.re ∧ z.re ≤ ‖z‖) ∧ (-‖z‖ ≤ z.im ∧ z.im ≤ ‖z‖) ∧
      ‖z‖ ≤ |z.re| + |z.im| := by
  have h := complexSquare z
  have hn := (lemma_4_6_11_zero z).1
  have hr : |z.re| ≤ ‖z‖ := by
    nlinarith [sq_abs z.re,sq_nonneg z.im,abs_nonneg z.re]
  have hi : |z.im| ≤ ‖z‖ := by
    nlinarith [sq_abs z.im,sq_nonneg z.re,abs_nonneg z.im]
  refine ⟨abs_le.mp hr,abs_le.mp hi,?_⟩
  nlinarith [sq_abs z.re,sq_abs z.im,abs_nonneg z.re,abs_nonneg z.im,
    mul_nonneg (abs_nonneg z.re) (abs_nonneg z.im)]

abbrev ComplexComponentBounds := lemma_4_6_11_parts

theorem exercise_4_6_6_hint (z w : ℂ) :
    (z * conj w).re ≤ ‖z‖ * ‖w‖ ∧
      (z * conj w + conj z * w).re ≤ 2 * ‖z‖ * ‖w‖ := by
  have h := (lemma_4_6_11_parts (z * conj w)).1.2
  rw [(lemma_4_6_11_mul z (conj w)).1,(lemma_4_6_11_mul w z).2] at h
  refine ⟨h,?_⟩
  have he := (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mp (exercise_4_6_5 (z*conj w)).1
  rw [map_mul,(lemma_4_6_9 w z).2.2.2.1] at he
  rw [← he,mul_re,ofReal_re,ofReal_im]
  norm_num at h ⊢
  linarith

abbrev ConjugateCrossTermBound := exercise_4_6_6_hint

theorem complexSumSquare (z w : ℂ) :
    ‖z+w‖^2 = ‖z‖^2 + ‖w‖^2 + (z * conj w + conj z * w).re := by
  simp only [complexSquare,add_re,add_im,conj_re,conj_im,mul_re]
  ring

theorem lemma_4_6_11_triangle (z w : ℂ) : ‖z+w‖ ≤ ‖z‖ + ‖w‖ := by
  have h := (exercise_4_6_6_hint z w).2
  nlinarith [complexSumSquare z w,norm_nonneg (z+w),norm_nonneg z,norm_nonneg w]

abbrev ComplexTriangleInequality := lemma_4_6_11_triangle

abbrev lemma_4_6_11 :=
  And.intro lemma_4_6_11_zero (And.intro lemma_4_6_11_square
    (And.intro lemma_4_6_11_mul (And.intro lemma_4_6_11_parts lemma_4_6_11_triangle)))

abbrev ComplexAbsoluteValueLaws := lemma_4_6_11
abbrev exercise_4_6_6 := lemma_4_6_11
abbrev VerifyComplexAbsoluteValue := exercise_4_6_6

end

end Tao.Analysis2.Chapter04
