import Tao.Analysis2.Chapter05.Characters

/-! Exercise 5.3.1 (PDF 115). Extend coefficient lists by zero to
a common symmetric interval. Distribute products over both finite
sums and add frequencies at the level of individual characters. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

variable {f g : ℝ → ℂ}

def truncated (N : ℕ) (c : ℤ → ℂ) (n : ℤ) := if n ∈ frequencyBand N then c n else 0

theorem padTrigSum {N M : ℕ} (h : N ≤ M) (c : ℤ → ℂ) :
    trigSum M (truncated N c) = trigSum N c := by
  funext x
  rw [trigSumAt,trigSumAt,← Finset.sum_subset (bandMonotone h)
    (show
      ∀ n ∈ frequencyBand M, n ∉ frequencyBand N → truncated N c n * character n x = 0 from fun n _ hn => by simp [truncated,hn])]
  exact Finset.sum_congr rfl fun n hn => by rw [truncated,if_pos hn]

theorem exercise_5_3_1_add (hf : TrigPolynomial f) (hg : TrigPolynomial g) :
    TrigPolynomial (f+g) := by
  obtain ⟨hf,N,c,rfl⟩ := hf
  obtain ⟨hg,M,d,rfl⟩ := hg
  refine ⟨sumPeriodic hf hg,max N M,truncated N c + truncated M d,?_⟩
  rw [← padTrigSum (le_max_left N M) c,← padTrigSum (le_max_right N M) d]
  funext x
  rw [Pi.add_apply,trigSumAt,trigSumAt,trigSumAt,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => by rw [Pi.add_apply,add_mul]

abbrev AddTrigPolynomials := @exercise_5_3_1_add

theorem singleCharacterTerm (a : ℂ) (n : ℤ) : TrigPolynomial (characterTerm a n) := by
  refine ⟨scalePeriodic a (p113_l29 n),n.natAbs,(fun k => if k=n then a else 0),?_⟩
  funext x
  have hn : n ∈ frequencyBand n.natAbs := by rw [inFrequencyBand]; omega
  rw [trigSumAt,Finset.sum_eq_single_of_mem n hn]
  · simp [characterTerm]
  · intro m _ h
    simp [h]

theorem characterPolynomial (n : ℤ) : TrigPolynomial (character n) := by
  rw [show character n = characterTerm 1 n by funext x; simp [characterTerm]]
  exact singleCharacterTerm _ _

theorem constantPolynomial (c : ℂ) : TrigPolynomial (fun _ => c) := by
  rw [show (fun _ : ℝ => c) = characterTerm c 0 by funext x; simp [characterTerm,characterZero]]
  exact singleCharacterTerm _ _

theorem scalePolynomial (c : ℂ) (hf : TrigPolynomial f) : TrigPolynomial (fun t => c * f t) := by
  obtain ⟨hf,N,d,rfl⟩ := hf
  refine ⟨scalePeriodic c hf,N,fun n => c*d n,?_⟩
  funext x
  simp only [trigSumAt,Finset.mul_sum,mul_assoc]

theorem finiteTrigSum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, TrigPolynomial (F i)) : TrigPolynomial (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact constantPolynomial 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact exercise_5_3_1_add (h _ (Finset.mem_insert_self ..))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem characterTermProduct (a b : ℂ) (m n : ℤ) :
    characterTerm a m * characterTerm b n = characterTerm (a*b) (m+n) := by
  funext x
  simp only [Pi.mul_apply,characterTerm,characterAdd]
  ring

theorem exercise_5_3_1_mul (hf : TrigPolynomial f) (hg : TrigPolynomial g) :
    TrigPolynomial (f*g) := by
  obtain ⟨_,N,c,rfl⟩ := hf
  obtain ⟨_,M,d,rfl⟩ := hg
  unfold trigSum
  rw [Finset.sum_mul]
  apply finiteTrigSum
  intro n _
  rw [Finset.mul_sum]
  apply finiteTrigSum
  intro m _
  rw [characterTermProduct]
  exact singleCharacterTerm _ _

abbrev MultiplyTrigPolynomials := @exercise_5_3_1_mul

abbrev exercise_5_3_1 := And.intro (@exercise_5_3_1_add) (@exercise_5_3_1_mul)
abbrev TrigPolynomialAlgebra := exercise_5_3_1

end

end Tao.Analysis2.Chapter05
