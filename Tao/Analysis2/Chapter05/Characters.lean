import Tao.Analysis2.Chapter05.MeanSquareExamples
import Tao.Analysis2.Chapter05.PeriodicNormLaws
import Mathlib.Data.Int.Interval

/-! Definitions 5.3.1 and 5.3.2 (PDF 113). Index the symmetric
finite sum by integers and choose its nonnegative cutoff as a
natural number. Characters are the integral-frequency harmonics of
§5.1. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter04
open scoped ComplexConjugate

def definition_5_3_1 (n : ℤ) := harmonic n

abbrev character := definition_5_3_1

theorem p113_l29 (n : ℤ) : ContinuousPeriodic (character n) := (p109_l17 n).2.2

abbrev ContinuousPeriodicCharacter := p113_l29

theorem characterZero : character 0 = 1 := by
  funext t
  simp [character,definition_5_3_1,harmonic,imaginaryExp,angle,complexExpZero]

theorem characterNeg (n : ℤ) (x : ℝ) : character (-n) x = conj (character n x) := by
  unfold character definition_5_3_1
  rw [harmonicConjugate,Int.cast_neg]

theorem characterAdd (n m : ℤ) : character (n+m) = character n * character m := by
  funext t
  unfold character definition_5_3_1 harmonic imaginaryExp angle
  rw [Pi.mul_apply,← exercise_4_6_12_add]
  congr 1
  push_cast
  ring

def frequencyBand (N : ℕ) : Finset ℤ := Finset.Icc (-(N:ℤ)) (N:ℤ)

theorem inFrequencyBand {n : ℤ} {N : ℕ} :
    n ∈ frequencyBand N ↔ -(N:ℤ) ≤ n ∧ n ≤ N := Finset.mem_Icc

theorem bandMonotone : Monotone frequencyBand := by
  intro N M h n hn
  rw [inFrequencyBand] at hn ⊢
  omega

def characterTerm (c : ℂ) (n : ℤ) : ℝ → ℂ := fun t => c * character n t

def trigSum (N : ℕ) (c : ℤ → ℂ) := ∑ n ∈ frequencyBand N, characterTerm (c n) n

def definition_5_3_2 (f : ℝ → ℂ) :=
  ContinuousPeriodic f ∧ ∃ (N : ℕ) (c : ℤ → ℂ), f = trigSum N c

abbrev TrigPolynomial := definition_5_3_2

theorem periodicFiniteSum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, ContinuousPeriodic (F i)) : ContinuousPeriodic (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact p109_l18 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact sumPeriodic (h _ (Finset.mem_insert_self ..))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem periodicTrigSum (N : ℕ) (c : ℤ → ℂ) : ContinuousPeriodic (trigSum N c) :=
  periodicFiniteSum _ _ (fun n _ => scalePeriodic _ (p113_l29 n))

theorem trigSumPolynomial (N : ℕ) (c : ℤ → ℂ) : TrigPolynomial (trigSum N c) :=
  ⟨periodicTrigSum _ _,N,c,rfl⟩

theorem trigSumAt (N : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    trigSum N c x = ∑ n ∈ frequencyBand N, c n * character n x := by
  rw [trigSum,Finset.sum_apply]
  rfl

end

end Tao.Analysis2.Chapter05
