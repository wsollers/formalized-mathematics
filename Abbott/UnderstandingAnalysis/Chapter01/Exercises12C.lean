import Abbott.UnderstandingAnalysis.Chapter01.Exercises12B
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Exercises 1.2.10–1.2.13: quantifiers and positive-index induction. -/
namespace Abbott.UnderstandingAnalysis.Chapter01

theorem exercise_1_2_10_a :
    ¬ ((0 : ℝ) < 0 ↔ ∀ ε > (0 : ℝ), 0 < 0 + ε) := by simp
abbrev StrictToleranceEquivalenceCounterexample := exercise_1_2_10_a

theorem exercise_1_2_10_b :
    (∀ ε > (0 : ℝ), 0 < 0 + ε) ∧ ¬ ((0 : ℝ) < 0) := by simp
abbrev StrictToleranceImplicationCounterexample := exercise_1_2_10_b

theorem exercise_1_2_10_c (a b : ℝ) :
    a ≤ b ↔ ∀ ε > (0 : ℝ), a < b + ε := by
  constructor
  · intro h ε hε; linarith
  · intro h
    by_contra! hab
    have hh := h ((a - b) / 2) (by linarith)
    linarith
abbrev NonStrictOrderByPositiveTolerances := exercise_1_2_10_c

theorem PositiveReciprocalSmall (x : ℝ) (hx : 0 < x) :
    ∃ n : ℕ+, 1 / (n : ℝ) < x := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
  refine ⟨⟨n + 1, by omega⟩, ?_⟩
  simpa using hn

theorem exercise_1_2_11_a :
    ((¬ (∀ a b : ℝ, a < b → ∃ n : ℕ+, a + 1 / (n : ℝ) < b)) ↔
      ∃ a b : ℝ, a < b ∧ ∀ n : ℕ+, b ≤ a + 1 / (n : ℝ)) ∧
    (∀ a b : ℝ, a < b → ∃ n : ℕ+, a + 1 / (n : ℝ) < b) := by
  constructor
  · simp only [not_forall, exists_prop, not_exists, not_lt]
  · intro a b hab
    obtain ⟨n, hn⟩ := PositiveReciprocalSmall (b - a) (sub_pos.mpr hab)
    exact ⟨n, by linarith⟩
abbrev NegationAndTruthOfReciprocalSeparation := exercise_1_2_11_a

theorem exercise_1_2_11_b :
    ((¬ (∃ x : ℝ, 0 < x ∧ ∀ n : ℕ+, x < 1 / (n : ℝ))) ↔
      ∀ x : ℝ, 0 < x → ∃ n : ℕ+, 1 / (n : ℝ) ≤ x) ∧
    (∀ x : ℝ, 0 < x → ∃ n : ℕ+, 1 / (n : ℝ) ≤ x) := by
  constructor
  · simp only [not_exists, not_and, not_forall, not_lt]
  · intro x hx
    obtain ⟨n, hn⟩ := PositiveReciprocalSmall x hx
    exact ⟨n, hn.le⟩
abbrev NegationAndFalsityOfPositiveInfinitesimal := exercise_1_2_11_b

theorem exercise_1_2_11_c :
    ((¬ (∀ a b : ℝ, a < b → ∃ q : ℚ, a < q ∧ (q : ℝ) < b)) ↔
      ∃ a b : ℝ, a < b ∧ ∀ q : ℚ, (q : ℝ) ≤ a ∨ b ≤ q) ∧
    (∀ a b : ℝ, a < b → ∃ q : ℚ, a < q ∧ (q : ℝ) < b) := by
  constructor
  · simp only [not_forall, exists_prop, not_exists, not_and_or, not_lt]
  · intro a b hab; exact exists_rat_btwn hab
abbrev NegationAndTruthOfRationalDensity := exercise_1_2_11_c

noncomputable def definition_P026L024 (n : ℕ+) : ℝ :=
  PNat.recOn n 6 (fun _ y => (2 * y - 6) / 3)
noncomputable abbrev ExerciseRecursiveSequence := definition_P026L024

theorem ExerciseSequenceRecurrence (n : ℕ+) :
    ExerciseRecursiveSequence (n + 1) = (2 * ExerciseRecursiveSequence n - 6) / 3 :=
  PNat.recOn_succ n _ _

theorem exercise_1_2_12_a (n : ℕ+) : -6 < ExerciseRecursiveSequence n := by
  induction n using PNat.recOn with
  | one => change (-6 : ℝ) < 6; norm_num
  | succ n ih => rw [ExerciseSequenceRecurrence]; linarith
abbrev RecursiveSequenceLowerBound := exercise_1_2_12_a

theorem exercise_1_2_12_b (n : ℕ+) :
    ExerciseRecursiveSequence (n + 1) < ExerciseRecursiveSequence n := by
  rw [ExerciseSequenceRecurrence]
  linarith [exercise_1_2_12_a n]
abbrev RecursiveSequenceStrictlyDecreasing := exercise_1_2_12_b

theorem exercise_1_2_13_a {α : Type*} (A : ℕ+ → Set α) (n : ℕ+) :
    (⋃ i : ℕ+, ⋃ (_ : i ≤ n), A i)ᶜ = ⋂ i : ℕ+, ⋂ (_ : i ≤ n), (A i)ᶜ := by
  simp only [Set.compl_iUnion]
abbrev FiniteDeMorganLaw := @exercise_1_2_13_a

theorem exercise_1_2_13_b {α : Type*} (A : ℕ+ → Set α) :
    (⋃ i, A i)ᶜ = ⋂ i, (A i)ᶜ ∧
    (∀ n : ℕ+, (⋂ i : ℕ+, ⋂ (_ : i ≤ n), NaturalTails i).Nonempty) ∧
    (⋂ i : ℕ+, NaturalTails i) = ∅ := by
  refine ⟨Set.compl_iUnion A, ?_, example_P019L058⟩
  intro n
  refine ⟨n, ?_⟩
  simp only [Set.mem_iInter]
  intro i hi
  exact hi
abbrev InfiniteDeMorganAndFiniteInductionCounterexample := @exercise_1_2_13_b

end Abbott.UnderstandingAnalysis.Chapter01
