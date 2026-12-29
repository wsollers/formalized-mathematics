import Tao.Analysis2.Chapter05.Characters
import Tao.Analysis2.Chapter05.PeriodicNormLaws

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

theorem characterIntegral (n : ℤ) :
    complexIntegral 0 1 (character n) = if n = 0 then 1 else 0 := by
  by_cases h : n = 0
  · rw [if_pos h,h,characterZero,complexIntegralBridge (f := 1) zero_le_one (p109_l18 1).2]
    simp
  · rw [if_neg h]
    exact harmonicIntegral h

theorem lemma_5_3_5 (n m : ℤ) :
    PeriodicInner (character n) (character m) = (if n = m then 1 else 0) ∧
    PeriodicNorm (character n) = 1 := by
  refine ⟨?_,harmonicNorm n⟩
  have he := funext (characterProductConjugate n m)
  rw [PeriodicInner,he,characterIntegral]
  simp only [sub_eq_zero]

abbrev CharactersOrthonormal := lemma_5_3_5
abbrev exercise_5_3_2 := lemma_5_3_5
abbrev VerifyCharacterOrthogonality := exercise_5_3_2

end

end Tao.Analysis2.Chapter05
