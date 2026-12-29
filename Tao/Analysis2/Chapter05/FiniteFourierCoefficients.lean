import Tao.Analysis2.Chapter05.CharacterOrthogonality
import Tao.Analysis2.Chapter05.PeriodicNormLaws
import Tao.Analysis2.Chapter05.TrigPolynomialAlgebra

/-! Corollary 5.3.6 and Exercise 5.3.3 (PDF 114–116).
Expand the inner product in its first argument. Against one character
orthogonality isolates the coefficient. Against the polynomial itself
the terms are the squared moduli of those coefficients. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open scoped ComplexConjugate

variable {f g : ℝ → ℂ}

/-- The extension to general inputs agrees on continuous characters. -/
theorem extendedCharacterOrthonormal (n m : ℤ) :
    PeriodicInner (character n) (character m) = (if n = m then 1 else 0) ∧
    PeriodicNorm (character n) = 1 :=
  ⟨(periodicInnerExtension (characterFunction n) (characterFunction m)).trans (lemma_5_3_5 n m).1,
   (periodicNormExtension (characterFunction n)).trans (lemma_5_3_5 n m).2⟩

theorem innerFiniteSum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ s, ContinuousPeriodic (F i)) (hg : ContinuousPeriodic g) :
    PeriodicInner (∑ i ∈ s, F i) g = ∑ i ∈ s, PeriodicInner (F i) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,periodicInnerBridge
      (show Continuous (0:ℝ → ℂ) from continuous_const) hg.2]
    simp
  | @insert a s ha ih =>
    have hu := hF a (Finset.mem_insert_self ..)
    have hv : ∀ i ∈ s, ContinuousPeriodic (F i) :=
      fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha,Finset.sum_insert ha,
      innerSumLeft hu (periodicFiniteSum s F hv) hg,ih hv]

theorem innerTrigSum (N : ℕ) (c : ℤ → ℂ) (hg : ContinuousPeriodic g) :
    PeriodicInner (trigSum N c) g =
      ∑ n ∈ frequencyBand N, c n * PeriodicInner (character n) g := by
  unfold trigSum
  rw [innerFiniteSum (frequencyBand N) (fun n => characterTerm (c n) n)
    (fun n _ => scalePeriodic (c n) (p113_l29 n)) hg]
  exact Finset.sum_congr rfl fun n _ => innerScaleLeft (p113_l29 n) hg (c n)

theorem corollary_5_3_6_coeff (N : ℕ) (c : ℤ → ℂ) (n : ℤ) :
    PeriodicInner (trigSum N c) (character n) = truncated N c n := by
  rw [innerTrigSum N c (p113_l29 n),truncated]
  by_cases hn : n ∈ frequencyBand N
  · rw [if_pos hn,Finset.sum_eq_single_of_mem n hn]
    · simp [(extendedCharacterOrthonormal n n).1]
    · intro m _ hm
      simp [(extendedCharacterOrthonormal m n).1,hm]
  · rw [if_neg hn]
    exact Finset.sum_eq_zero (fun m hm => by
      have h : m ≠ n := fun he => hn (he ▸ hm)
      simp [(extendedCharacterOrthonormal m n).1,h])

abbrev RecoverTrigCoefficients := corollary_5_3_6_coeff

theorem corollary_5_3_6_norm (N : ℕ) (c : ℤ → ℂ) :
    PeriodicNorm (trigSum N c) ^ 2 = ∑ n ∈ frequencyBand N, ‖c n‖ ^ 2 := by
  have hf := periodicTrigSum N c
  apply Complex.ofReal_injective
  rw [← (extendedNormFormula hf).2.2,innerTrigSum N c hf,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [extendedInnerHermitian hf (p113_l29 n),corollary_5_3_6_coeff,truncated,if_pos hn,
    Complex.sq_norm,Complex.normSq_eq_conj_mul_self,mul_comm]

abbrev FinitePlancherel := corollary_5_3_6_norm

theorem corollary_5_3_6 (N : ℕ) (c : ℤ → ℂ) (he : f = trigSum N c) :
    (∀ n ∈ frequencyBand N, c n = PeriodicInner f (character n)) ∧
    (∀ n ∉ frequencyBand N, 0 = PeriodicInner f (character n)) ∧
    PeriodicNorm f ^ 2 = ∑ n ∈ frequencyBand N, ‖c n‖ ^ 2 := by
  subst f
  exact ⟨fun n hn => by rw [corollary_5_3_6_coeff,truncated,if_pos hn],
    fun n hn => by rw [corollary_5_3_6_coeff,truncated,if_neg hn],
    corollary_5_3_6_norm N c⟩

abbrev TrigPolynomialInnerFormulas := @corollary_5_3_6
abbrev exercise_5_3_3 := @corollary_5_3_6
abbrev VerifyTrigPolynomialFormulas := @exercise_5_3_3

end

end Tao.Analysis2.Chapter05
