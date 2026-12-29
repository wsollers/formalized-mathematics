import Tao.Analysis2.Chapter05.CharacterOrthogonality
import Tao.Analysis2.Chapter05.TrigPolynomialAlgebra

/-! Corollary 5.3.6, PDF 114. Exercise 5.3.3 on PDF 116 suggests
Lemma 5.3.5. Expand against a single character and use orthogonality. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

def trigSumFunction (N : ℕ) (c : ℤ → ℂ) : ContinuousPeriodicFunction :=
  ⟨trigSum N c, periodicTrigSum N c⟩

/-- Expand the first argument one frequency at a time. -/
theorem continuousInnerTrigSum (N : ℕ) (c : ℤ → ℂ) (g : ContinuousPeriodicFunction) :
    ContinuousPeriodicInner (trigSumFunction N c) g =
      ∑ n ∈ frequencyBand N, c n * ContinuousPeriodicInner (characterFunction n) g := by
  have expansion (s : Finset ℤ) (f : ContinuousPeriodicFunction)
      (formula : f.val = ∑ n ∈ s, characterTerm (c n) n) :
      ContinuousPeriodicInner f g =
        ∑ n ∈ s, c n * ContinuousPeriodicInner (characterFunction n) g := by
    induction s using Finset.induction_on generalizing f with
    | empty =>
      rw [continuousPeriodicInnerValue, formula, Finset.sum_empty, Finset.sum_empty]
      simp
    | @insert n s omitted prior =>
      let rest := ∑ m ∈ s, characterTerm (c m) m
      have periodic : ContinuousPeriodic rest :=
        periodicFiniteSum s _ fun m _ => scalePeriodic (c m) (p113_l29 m)
      have term : ContinuousPeriodic (characterTerm (c n) n) :=
        scalePeriodic (c n) (p113_l29 n)
      rw [Finset.sum_insert omitted] at formula ⊢
      have split : f = ⟨characterTerm (c n) n + rest, sumPeriodic term periodic⟩ :=
        Subtype.ext formula
      rw [split, (lemma_5_2_5_c term periodic g.property 0).1,
        prior ⟨rest, periodic⟩ rfl]
      exact congrArg (· + _) (lemma_5_2_5_c (p113_l29 n) g.property g.property (c n)).2
  exact expansion (frequencyBand N) _ rfl

theorem corollary_5_3_6_coeff (N : ℕ) (c : ℤ → ℂ) (n : ℤ) :
    ContinuousPeriodicInner (trigSumFunction N c) (characterFunction n) = truncated N c n := by
  rw [continuousInnerTrigSum, truncated]
  by_cases inside : n ∈ frequencyBand N
  · rw [if_pos inside, Finset.sum_eq_single_of_mem n inside]
    · simp [(lemma_5_3_5 n n).1]
    · intro m _ distinct
      simp [(lemma_5_3_5 m n).1, distinct]
  · rw [if_neg inside]
    apply Finset.sum_eq_zero
    intro m included
    have distinct : m ≠ n := fun equal => inside (equal ▸ included)
    simp [(lemma_5_3_5 m n).1, distinct]

abbrev RecoverTrigCoefficients := corollary_5_3_6_coeff

open scoped ComplexConjugate

/-- Corollary 5.3.6, PDF 114. Use the expansion suggested in Exercise
5.3.3. Swapping the inner product conjugates the recovered coefficient. -/
theorem corollary_5_3_6_norm (N : ℕ) (c : ℤ → ℂ) :
    ContinuousPeriodicNorm (trigSumFunction N c) ^ 2 =
      ∑ n ∈ frequencyBand N, ‖c n‖ ^ 2 := by
  have self : ContinuousPeriodicInner (trigSumFunction N c) (trigSumFunction N c) =
      ((ContinuousPeriodicNorm (trigSumFunction N c) ^ 2 : ℝ) : ℂ) :=
    (p111_l33 (periodicTrigSum N c)).2.2
  apply Complex.ofReal_injective
  rw [← self, continuousInnerTrigSum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n inside
  have swap : ContinuousPeriodicInner (characterFunction n) (trigSumFunction N c) =
      conj (ContinuousPeriodicInner (trigSumFunction N c) (characterFunction n)) :=
    lemma_5_2_5_a (periodicTrigSum N c) (p113_l29 n)
  rw [swap, corollary_5_3_6_coeff, truncated, if_pos inside,
    Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]

abbrev FinitePlancherel := corollary_5_3_6_norm

/-- Corollary 5.3.6, PDF 114. State the three identities for the
given function, with the frequency inequalities as printed. -/
theorem corollary_5_3_6 {f : ContinuousPeriodicFunction} (N : ℕ) (c : ℤ → ℂ)
    (expansion : f.val = trigSum N c) :
    (∀ n : ℤ, -(N : ℤ) ≤ n → n ≤ N →
      c n = ContinuousPeriodicInner f (characterFunction n)) ∧
    (∀ n : ℤ, n > N ∨ n < -(N : ℤ) →
      0 = ContinuousPeriodicInner f (characterFunction n)) ∧
    ContinuousPeriodicNorm f ^ 2 = ∑ n ∈ frequencyBand N, ‖c n‖ ^ 2 := by
  have same : f = trigSumFunction N c := Subtype.ext expansion
  rw [same]
  refine ⟨?_, ?_, corollary_5_3_6_norm N c⟩
  · intro n lower upper
    have inside := inFrequencyBand.mpr ⟨lower, upper⟩
    rw [corollary_5_3_6_coeff, truncated, if_pos inside]
  · intro n outside
    have omitted : n ∉ frequencyBand N := by
      rw [inFrequencyBand]
      omega
    rw [corollary_5_3_6_coeff, truncated, if_neg omitted]

abbrev TrigPolynomialInnerFormulas := @corollary_5_3_6
abbrev exercise_5_3_3 := @corollary_5_3_6
abbrev VerifyTrigPolynomialFormulas := @exercise_5_3_3

end

end Tao.Analysis2.Chapter05
