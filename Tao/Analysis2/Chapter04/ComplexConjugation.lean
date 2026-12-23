import Tao.Analysis2.Chapter04.ComplexPairs
import Mathlib.Tactic.Linarith

/-! Definition 4.6.8, Lemma 4.6.9 and Exercises 4.6.4–5 (PDF 98, 101). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Complex
open scoped ComplexConjugate

theorem definition_4_6_8 (a b : ℝ) :
    ((a:ℂ)+b*I).re = a ∧ ((a:ℂ)+b*I).im = b := by simp

abbrev ComplexParts := definition_4_6_8

theorem p098_l21 (z : ℂ) :
    (3 + 4*I).re = 3 ∧ (3 + 4*I).im = 4 ∧ z = z.re + I*z.im := by
  refine ⟨?_,?_,?_⟩
  · norm_num
  · norm_num
  · apply Complex.ext <;> simp

abbrev ComplexReconstruction := p098_l21

def definition_4_6_8_real (z : ℂ) := ∃ a : ℝ, z = a

abbrev IsPureReal := definition_4_6_8_real

def definition_4_6_8_imaginary (z : ℂ) := z.re = 0

abbrev IsPureImaginary := definition_4_6_8_imaginary

theorem p098_l22 (z : ℂ) : IsPureReal z ↔ z.im = 0 := by
  constructor
  · rintro ⟨a,rfl⟩
    rfl
  · intro h
    exact ⟨z.re,by apply Complex.ext <;> simp [h]⟩

abbrev RealIffImaginaryPartZero := p098_l22

theorem p098_l23 :
    IsPureImaginary (4*I) ∧ ¬IsPureReal (3+4*I) ∧ ¬IsPureImaginary (3+4*I) ∧
    IsPureReal 0 ∧ IsPureImaginary 0 := by
  norm_num [p098_l22,IsPureImaginary,definition_4_6_8_imaginary]

abbrev RealImaginaryExamples := p098_l23

theorem definition_4_6_8_conj (z : ℂ) : conj z = z.re - I*z.im := by apply Complex.ext <;> simp

abbrev ComplexConjugateFormula := definition_4_6_8_conj

theorem p098_l25 :
    conj (3+4*I) = 3-4*I ∧ conj I = -I ∧ conj (3:ℂ) = 3 := by
  norm_num [Complex.ext_iff]

abbrev ComplexConjugateExamples := p098_l25

theorem lemma_4_6_9 (z w : ℂ) :
    conj (z+w) = conj z + conj w ∧ conj (-z) = -conj z ∧
    conj (z*w) = conj z * conj w ∧ conj (conj z) = z ∧
    (conj z = conj w ↔ z = w) ∧ (conj z = z ↔ IsPureReal z) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply Complex.ext <;> simp only [conj_re,conj_im,add_re,add_im]
    ring
  · apply Complex.ext <;> simp only [conj_re,conj_im,neg_re,neg_im]
  · apply Complex.ext <;> simp only [conj_re,conj_im,mul_re,mul_im] <;> ring
  · apply Complex.ext <;> simp only [conj_re,conj_im,neg_neg]
  · simp only [Complex.ext_iff,conj_re,conj_im,neg_inj]
  · rw [Complex.ext_iff,conj_re,conj_im,p098_l22]
    exact ⟨fun h => by linarith [h.2],fun h => ⟨rfl,by rw [h,neg_zero]⟩⟩

abbrev ComplexConjugationLaws := lemma_4_6_9
abbrev exercise_4_6_4 := lemma_4_6_9
abbrev VerifyConjugationLaws := exercise_4_6_4

theorem exercise_4_6_5 (z : ℂ) :
    (z.re:ℂ) = (z + conj z)/2 ∧ (z.im:ℂ) = (z - conj z)/(2*I) := by
  constructor
  · apply (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mpr
    apply Complex.ext <;> simp
    ring
  · apply (eq_div_iff (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) I_ne_zero)).mpr
    apply Complex.ext <;> simp
    ring

abbrev RecoverPartsByConjugation := exercise_4_6_5

end

end Tao.Analysis2.Chapter04
