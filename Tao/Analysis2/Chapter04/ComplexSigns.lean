import Tao.Analysis2.Chapter04.ComplexPairs

/-! Exercise 4.6.11 (PDF 101). Trichotomy forces the square of
every nonzero number to be positive, first for one and then for i. -/

namespace Tao.Analysis2.Chapter04

open Complex

structure ComplexSigns (positive negative : ℂ → Prop) : Prop where
  trichotomy : ∀ z, (positive z ∧ ¬negative z ∧ z ≠ 0) ∨
    (negative z ∧ ¬positive z ∧ z ≠ 0) ∨ (z = 0 ∧ ¬positive z ∧ ¬negative z)
  negation : ∀ z, (positive z → negative (-z)) ∧ (negative z → positive (-z))
  additivity : ∀ z w, positive z → positive w → positive (z+w)
  multiplicativity : ∀ z w, positive z → positive w → positive (z*w)

variable {P N : ℂ → Prop}

theorem ComplexSigns.squarePositive (h : ComplexSigns P N) {z : ℂ} (hz : z ≠ 0) :
    P (z^2) := by
  rw [sq]
  rcases h.trichotomy z with ⟨hp,_⟩|⟨hn,_⟩|⟨h₀,_⟩
  · exact h.multiplicativity z z hp hp
  · have hp := (h.negation z).2 hn
    simpa only [neg_mul_neg] using h.multiplicativity _ _ hp hp
  · exact (hz h₀).elim

theorem exercise_4_6_11_hint (h : ComplexSigns P N) : P 1 ∧ N (-1) := by
  have hp : P 1 := by simpa using h.squarePositive (one_ne_zero : (1:ℂ) ≠ 0)
  exact ⟨hp,(h.negation _).1 hp⟩

abbrev PositiveOneNegativeMinusOne := @exercise_4_6_11_hint

theorem exercise_4_6_11 : ¬∃ P N, ComplexSigns P N := by
  rintro ⟨P,N,h⟩
  have hn := (exercise_4_6_11_hint h).2
  have hp := h.squarePositive I_ne_zero
  rw [(lemma_4_6_7 I).2.1] at hp
  rcases h.trichotomy (-1) with ⟨_,k,_⟩|⟨_,k,_⟩|⟨_,k,_⟩
  · exact k hn
  · exact k hp
  · exact k hp

abbrev NoCompatibleComplexSigns := exercise_4_6_11

end Tao.Analysis2.Chapter04
