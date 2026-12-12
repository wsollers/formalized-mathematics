import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.ComplexNumbers

/-! Chapter 1, Notation 1.34 and Schwarz's inequality 1.35; PDF 24–25. -/

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

open scoped BigOperators

/-- `Fin n` indexes the source's n terms; index j corresponds to source index j+1. -/
noncomputable def notation_1_34 {n : ℕ} (x : Fin n → ℂ) : ℂ := ∑ j, x j
noncomputable abbrev FiniteComplexSum := @notation_1_34

theorem schwarz_zero_sum {n : ℕ} (b : Fin n → ℂ)
    (h : ∑ j, ‖b j‖ ^ 2 = 0) : ∀ j, b j = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖b j‖)).mp h
  intro j
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hz j (Finset.mem_univ j)))
abbrev SchwarzZeroSumForcesZeroTerms := @schwarz_zero_sum

theorem helper_schwarz_summand (B : ℝ) (a b C : ℂ) :
    ‖(B : ℂ) * a - C * b‖ ^ 2 =
      B ^ 2 * ‖a‖ ^ 2 - 2 * B * (a * starRingEnd ℂ b * starRingEnd ℂ C).re +
      ‖C‖ ^ 2 * ‖b‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring
abbrev SchwarzSummandExpansion := @helper_schwarz_summand

theorem schwarz_residual_identity {n : ℕ} (a b : Fin n → ℂ) :
    let A := ∑ j, ‖a j‖ ^ 2
    let B := ∑ j, ‖b j‖ ^ 2
    let C := ∑ j, a j * starRingEnd ℂ (b j)
    ∑ j, ‖(B : ℂ) * a j - C * b j‖ ^ 2 = B * (A * B - ‖C‖ ^ 2) := by
  dsimp only
  simp_rw [helper_schwarz_summand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [← Finset.mul_sum]
  rw [← Complex.re_sum, ← Finset.sum_mul, Complex.mul_conj]
  simp only [Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  ring
abbrev SchwarzResidualSumIdentity := @schwarz_residual_identity

theorem schwarz_residual_nonnegative {n : ℕ} (a b : Fin n → ℂ) :
    (∑ j, ‖b j‖ ^ 2) * ((∑ j, ‖a j‖ ^ 2) * (∑ j, ‖b j‖ ^ 2) -
      ‖∑ j, a j * starRingEnd ℂ (b j)‖ ^ 2) ≥ 0 := by
  rw [← schwarz_residual_identity a b]
  exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
abbrev SchwarzResidualNonnegative := @schwarz_residual_nonnegative

theorem theorem_1_35 {n : ℕ} (a b : Fin n → ℂ) :
    ‖∑ j, a j * starRingEnd ℂ (b j)‖ ^ 2 ≤
      (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := by
  by_cases hB : ∑ j, ‖b j‖ ^ 2 = 0
  · simp [schwarz_zero_sum b hB]
  · have hpos : 0 < ∑ j, ‖b j‖ ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun j _ => sq_nonneg ‖b j‖)) (Ne.symm hB)
    have hres := schwarz_residual_nonnegative a b
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hpos).mp hres)
abbrev ComplexSchwarzInequality := @theorem_1_35

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter01
