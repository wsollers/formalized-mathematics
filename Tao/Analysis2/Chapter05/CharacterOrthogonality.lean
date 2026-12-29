import Tao.Analysis2.Chapter05.Characters

/-! Lemma 5.3.5 and Exercise 5.3.2 (PDF 114–115).
Products against conjugates subtract frequencies. Evaluate the
constant integrand directly, and use the exponential primitive
from Example 5.2.3 for all remaining terms. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open scoped ComplexConjugate

theorem characterProductConjugate (n m : ℤ) (x : ℝ) :
    character n x * conj (character m x) = character (n-m) x := by
  rw [sub_eq_add_neg,characterAdd,Pi.mul_apply,characterNeg]

/-- Each character is an element of the space in Definition 5.2.1. -/
def characterFunction (n : ℤ) : ContinuousPeriodicFunction := ⟨character n, p113_l29 n⟩

/-- At frequency zero the area is one. At every nonzero integer
frequency the primitive in Example 5.2.3 has equal endpoint values. -/
theorem characterIntegral (n : ℤ) :
    ComplexArea 0 1 (character n) (if n = 0 then 1 else 0) := by
  have area := continuousComplexArea zero_le_one (p113_l29 n).2
  by_cases zero : n = 0
  · subst n
    simpa [characterZero] using area
  · have cancellation : (∫ t in (0 : ℝ)..1, character n t) = 0 :=
      harmonicPeriodIntegral zero
    rw [if_neg zero]
    rwa [cancellation] at area

theorem lemma_5_3_5 (n m : ℤ) :
    ContinuousPeriodicInner (characterFunction n) (characterFunction m) =
      (if n = m then 1 else 0) ∧
    ContinuousPeriodicNorm (characterFunction n) = 1 := by
  refine ⟨?_, continuousHarmonicNorm n⟩
  have area := remark_5_2_4 (p113_l29 n) (p113_l29 m)
  rw [funext (characterProductConjugate n m)] at area
  simpa only [characterFunction, sub_eq_zero] using area.unique (characterIntegral (n-m))

abbrev CharactersOrthonormal := lemma_5_3_5
abbrev exercise_5_3_2 := lemma_5_3_5
abbrev VerifyCharacterOrthogonality := exercise_5_3_2

end

end Tao.Analysis2.Chapter05
