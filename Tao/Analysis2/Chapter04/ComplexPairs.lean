import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Definitions 4.6.1–5, Lemmas 4.6.4, 4.6.6 and 4.6.7, Exercises
4.6.1–3 (PDF 96–98, 101). A complex number is represented by its two
real coordinates. Check the operations and their laws coordinatewise. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Complex

def definition_4_6_2 (a b : ℝ) : ℂ := ⟨a,b⟩

abbrev complexPair := definition_4_6_2

theorem definition_4_6_2_eq (a b c d : ℝ) :
    complexPair a b = complexPair c d ↔ a = c ∧ b = d := by
  exact Complex.ext_iff

abbrev ComplexPairEquality := definition_4_6_2_eq

def p096_l26 : ℂ ≃ ℝ × ℝ where
  toFun z := (z.re,z.im)
  invFun p := complexPair p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

abbrev ComplexPairBijection := p096_l26

theorem p096_l24 :
    complexPair (2+1) (3+4) = complexPair 3 7 ∧
    complexPair 2 1 ≠ complexPair 1 2 ∧ complexPair 2 4 ≠ complexPair 2 (-4) := by
  norm_num [definition_4_6_2_eq]

abbrev ComplexPairExamples := p096_l24

theorem definition_4_6_3 (a b c d : ℝ) :
    complexPair a b + complexPair c d = complexPair (a+c) (b+d) ∧
    -complexPair a b = complexPair (-a) (-b) ∧ (0:ℂ) = complexPair 0 0 :=
  ⟨rfl,rfl,rfl⟩

abbrev ComplexAdditionNegationZero := definition_4_6_3

theorem p097_l03 :
    complexPair 2 4 + complexPair 3 (-1) = complexPair 5 3 ∧
    -complexPair 3 (-1) = complexPair (-3) 1 := by
  norm_num [Complex.ext_iff,complexPair,definition_4_6_2]

abbrev ComplexAdditionExamples := p097_l03

theorem p097_l07 {z w z' w' : ℂ} (hz : z = z') (hw : w = w') :
    z+w = z'+w' ∧ -z = -z' := by rw [hz,hw]; exact ⟨rfl,rfl⟩

abbrev ComplexAdditionWellDefined := @p097_l07

theorem lemma_4_6_4 (z w t : ℂ) :
    z+w = w+z ∧ (z+w)+t = z+(w+t) ∧ z+0=z ∧ 0+z=z ∧ z+(-z)=0 ∧ (-z)+z=0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply Complex.ext <;> simp only [add_re,add_im,neg_re,neg_im,
    zero_re,zero_im] <;> ring

abbrev ComplexAdditiveGroupLaws := lemma_4_6_4
abbrev exercise_4_6_1 := lemma_4_6_4
abbrev VerifyComplexAddition := exercise_4_6_1

theorem definition_4_6_5 (a b c d : ℝ) :
    complexPair a b * complexPair c d = complexPair (a*c-b*d) (a*d+b*c) ∧
    (1:ℂ) = complexPair 1 0 := ⟨rfl,rfl⟩

abbrev ComplexMultiplicationAndOne := definition_4_6_5

theorem p097_l26 {z w z' w' : ℂ} (hz : z = z') (hw : w = w') :
    z*w = z'*w' := by rw [hz,hw]

abbrev ComplexMultiplicationWellDefined := @p097_l26

theorem lemma_4_6_6 (z w t : ℂ) :
    z*w = w*z ∧ (z*w)*t = z*(w*t) ∧ z*1=z ∧ 1*z=z ∧
      z*(w+t) = z*w+z*t ∧ (w+t)*z = w*z+t*z := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply Complex.ext <;>
    simp only [mul_re,mul_im,add_re,add_im,one_re,one_im] <;> ring

abbrev ComplexRingLaws := lemma_4_6_6
abbrev exercise_4_6_2 := lemma_4_6_6
abbrev VerifyComplexMultiplication := exercise_4_6_2

theorem p097_l35 (z w : ℂ) : z-w = z+(-w) := sub_eq_add_neg _ _

abbrev ComplexSubtraction := p097_l35

theorem p097_l36 (x y z : ℝ) :
    (x:ℂ) = complexPair x 0 ∧ (x=y ↔ (x:ℂ) = y) ∧
    (x+y=z ↔ (x:ℂ)+y=z) ∧ (x = -y ↔ (x:ℂ) = -y) ∧ (x*y=z ↔ (x:ℂ)*y=z) := by
  refine ⟨rfl,?_,?_,?_,?_⟩ <;> simp [Complex.ext_iff]

abbrev RealEmbeddingArithmetic := p097_l36

theorem p098_l06 :
    3 * complexPair 2 4 = complexPair 6 12 ∧ ((0:ℝ):ℂ) = 0 ∧ ((1:ℝ):ℂ) = 1 := by
  norm_num [Complex.ext_iff,complexPair,definition_4_6_2]

abbrev RealEmbeddingExamples := p098_l06

theorem p098_l10 : I = complexPair 0 1 := rfl

abbrev ImaginaryUnitPair := p098_l10

theorem lemma_4_6_7 (z : ℂ) :
    (∃! p : ℝ × ℝ, z = p.1 + p.2 * I) ∧ I^2 = -1 ∧ -z = (-1)*z := by
  refine ⟨⟨(z.re,z.im),?_,?_⟩,?_,?_⟩
  · apply Complex.ext <;> simp
  · rintro ⟨a,b⟩ h
    exact Prod.ext (by simpa using (congrArg Complex.re h).symm)
      (by simpa using (congrArg Complex.im h).symm)
  · rw [sq]
    apply Complex.ext <;> simp only [mul_re,mul_im,I_re,I_im,neg_re,neg_im,one_re,one_im] <;> norm_num
  · apply Complex.ext <;> simp

abbrev UniqueCartesianRepresentation := lemma_4_6_7
abbrev definition_4_6_1 := lemma_4_6_7
abbrev InformalComplexRepresentation := definition_4_6_1
abbrev exercise_4_6_3 := lemma_4_6_7
abbrev VerifyImaginaryUnit := exercise_4_6_3

end

end Tao.Analysis2.Chapter04
