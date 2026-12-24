import Tao.Analysis2.Chapter05.TrigPolynomialAlgebra

/-! Examples 5.3.3 and 5.3.4 (PDF 113–114). Exhibit the five
coefficients of the first polynomial, then pair opposite frequencies
using the imaginary exponential formula. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter04 Complex
open scoped ComplexConjugate

def fiveTerms := characterTerm 4 (-2) + characterTerm I (-1) + characterTerm (-2) 0 +
  characterTerm 0 1 + characterTerm (-3) 2

theorem example_5_3_3 :
    TrigPolynomial fiveTerms ∧
    ∀ x : ℝ, fiveTerms x = 4 * imaginaryExp (-4*firstSineZero*x) +
      I * imaginaryExp (-2*firstSineZero*x) - 2 - 3 * imaginaryExp (4*firstSineZero*x) := by
  constructor
  · unfold fiveTerms
    repeat' first | apply exercise_5_3_1_add | exact singleCharacterTerm _ _
  · intro x
    simp only [fiveTerms,Pi.add_apply,characterTerm,characterZero,Pi.one_apply,
      zero_mul,add_zero,mul_one]
    unfold character definition_5_3_1 harmonic angle
    push_cast
    ring_nf

abbrev FiveTermTrigPolynomial := example_5_3_3

theorem characterFormula (n : ℤ) (x : ℝ) :
    character n x = cosineWave n x + I * sineWave n x :=
  (theorem_4_7_2_f _).1

theorem oppositeCharacterFormula (n : ℤ) (x : ℝ) :
    character (-n) x = cosineWave n x - I * sineWave n x := by
  rw [characterNeg,characterFormula,cosineWave,sineWave,map_add,map_mul,
    conj_I,conj_ofReal,conj_ofReal,neg_mul,sub_eq_add_neg]

theorem example_5_3_4_cos (n : ℤ) :
    cosineWave n = characterTerm (1/2) (-n) + characterTerm (1/2) n ∧
    TrigPolynomial (cosineWave n) := by
  have he : cosineWave n = characterTerm (1/2) (-n) + characterTerm (1/2) n := by
    funext t
    rw [Pi.add_apply,characterTerm,characterTerm,oppositeCharacterFormula,characterFormula]
    ring
  exact ⟨he,he.symm ▸ exercise_5_3_1_add (singleCharacterTerm _ _) (singleCharacterTerm _ _)⟩

abbrev CosineAsTrigPolynomial := example_5_3_4_cos

theorem example_5_3_4_sin (n : ℤ) :
    sineWave n = characterTerm (-(1/(2*I))) (-n) + characterTerm (1/(2*I)) n ∧
    TrigPolynomial (sineWave n) := by
  have he : sineWave n = characterTerm (-(1/(2*I))) (-n) + characterTerm (1/(2*I)) n := by
    funext t
    rw [Pi.add_apply,characterTerm,characterTerm,oppositeCharacterFormula,characterFormula]
    field_simp [I_ne_zero]
    ring
  exact ⟨he,he.symm ▸ exercise_5_3_1_add (singleCharacterTerm _ _) (singleCharacterTerm _ _)⟩

abbrev SineAsTrigPolynomial := example_5_3_4_sin

theorem example_5_3_4 (s : Finset ℤ) (a b : ℤ → ℂ) :
    TrigPolynomial (∑ n ∈ s, ((fun t => a n * cosineWave n t) + (fun t => b n * sineWave n t))) := by
  apply finiteTrigSum
  exact fun n _ => exercise_5_3_1_add (scalePolynomial _ (example_5_3_4_cos n).2)
    (scalePolynomial _ (example_5_3_4_sin n).2)

abbrev FiniteTrigLinearCombinations := example_5_3_4

theorem p114_l15 :
    TrigPolynomial (fun x => 3 + I*cosineWave 1 x + 4*I*sineWave 2 x) := by
  have hc := (example_5_3_4_cos 1).2
  have hs := (example_5_3_4_sin 2).2
  norm_num at hc hs
  exact exercise_5_3_1_add (exercise_5_3_1_add (constantPolynomial 3) (scalePolynomial I hc))
    (scalePolynomial (4*I) hs)

abbrev MixedTrigPolynomial := p114_l15

end

end Tao.Analysis2.Chapter05
