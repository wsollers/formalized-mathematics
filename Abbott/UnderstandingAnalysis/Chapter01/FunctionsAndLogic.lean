import Abbott.UnderstandingAnalysis.Chapter01.Sets
import Mathlib.Topology.MetricSpace.Basic

/-! Section 1.2: functions, absolute value, equality, and induction. -/
namespace Abbott.UnderstandingAnalysis.Chapter01

universe u v

abbrev definition_1_2_3 {α : Type u} {β : Type v} (A : Set α) (B : Set β) := A → B
abbrev FunctionBetweenSets := @definition_1_2_3

theorem theorem_P020L023 {α : Type u} {β : Type v} (f : α → β) (x : α) :
    ∃! y, f x = y := ⟨f x, rfl, fun _ h => h.symm⟩
abbrev FunctionValueUnique := @theorem_P020L023

theorem definition_P020L026 {α : Type u} {β : Type v} (f : α → β) (y : β) :
    y ∈ Set.range f ↔ ∃ x, y = f x := by simp [Set.mem_range, eq_comm]
abbrev FunctionRangeMembership := @definition_P020L026

theorem theorem_P020L025 : Set.range (fun _ : ℝ => (0 : ℝ)) ≠ Set.univ := by
  intro h
  have : (1 : ℝ) ∈ Set.range (fun _ : ℝ => (0 : ℝ)) := h ▸ Set.mem_univ 1
  simp at this
abbrev RangeNeedNotEqualCodomain := theorem_P020L025

def example_P020L038a (x : ℝ) : ℝ := x ^ 2 + 1
abbrev PolynomialFunctionExample := example_P020L038a

noncomputable def example_P020L038b (x : ℝ) : ℝ := Real.sqrt (x ^ 4 + 4)
noncomputable abbrev SquareRootFunctionExample := example_P020L038b

noncomputable def example_1_2_4 (x : ℝ) : ℝ :=
  (Set.range (fun q : ℚ => (q : ℝ))).indicator (fun _ => 1) x
noncomputable abbrev DirichletFunction := example_1_2_4

theorem example_P020L042 (q : ℚ) : DirichletFunction q = 1 := by
  simp [DirichletFunction, example_1_2_4]
abbrev DirichletAtRationals := example_P020L042

theorem example_P020L044 (x : ℝ) (hx : Irrational x) : DirichletFunction x = 0 := by
  exact Set.indicator_of_notMem hx _
abbrev DirichletAtIrrationals := example_P020L044

theorem example_P020L046 : Set.range DirichletFunction = {0, 1} := by
  classical
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    by_cases h : x ∈ Set.range (fun q : ℚ => (q : ℝ))
    · simp [DirichletFunction, example_1_2_4, Set.indicator_of_mem h]
    · simp [DirichletFunction, example_1_2_4, Set.indicator_of_notMem h]
  · intro hy
    rcases Set.mem_insert_iff.mp hy with h | h
    · subst y
      exact ⟨Real.sqrt 2, example_P020L044 _ irrational_sqrt_two⟩
    · have hy : y = 1 := h
      subst y
      exact ⟨(0 : ℚ), example_P020L042 0⟩
abbrev DirichletRange := example_P020L046

theorem definition_1_2_5 (x : ℝ) : |x| = if 0 ≤ x then x else -x := by
  split_ifs with h
  · exact abs_of_nonneg h
  · exact abs_of_neg (lt_of_not_ge h)
abbrev AbsoluteValuePiecewise := definition_1_2_5

theorem example_1_2_5_i (a b : ℝ) : |a * b| = |a| * |b| := abs_mul a b
abbrev AbsoluteValueMultiplicative := example_1_2_5_i

theorem example_1_2_5_ii (a b : ℝ) : |a + b| ≤ |a| + |b| := abs_add_le a b
abbrev TriangleInequality := example_1_2_5_ii

theorem theorem_P021L026 (a b c : ℝ) : |a - b| = |(a - c) + (c - b)| := by
  congr 1
  ring
abbrev DifferenceThroughIntermediatePoint := theorem_P021L026

theorem theorem_P021L032 (a b c : ℝ) : |a - b| ≤ |a - c| + |c - b| := by
  rw [theorem_P021L026 a b c]
  exact abs_add_le _ _
abbrev TriangleInequalityThroughPoint := theorem_P021L032

theorem theorem_P021L034 (a b : ℝ) : |a - b| = |b - a| := abs_sub_comm a b
abbrev AbsoluteDifferenceSymmetric := theorem_P021L034

theorem definition_P021L034 (a b : ℝ) : dist a b = |a - b| := Real.dist_eq a b
abbrev RealDistanceIsAbsoluteDifference := definition_P021L034

theorem theorem_P022L010 (p : Prop) : (¬ p → False) → p := Classical.byContradiction
abbrev ProofByContradiction := theorem_P022L010

theorem theorem_P022L019 (p q : Prop) : (p → q) ↔ (¬ q → ¬ p) := by tauto
abbrev ContrapositiveEquivalence := theorem_P022L019

theorem theorem_1_2_6 (a b : ℝ) : a = b ↔ ∀ ε > 0, |a - b| < ε := by
  constructor
  · rintro rfl ε hε
    simpa using hε
  · intro h
    by_contra hab
    have hp : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
    exact (lt_irrefl _ (h _ hp))
abbrev EqualityByEveryPositiveTolerance := theorem_1_2_6

theorem definition_P022L027 (p q : Prop) : (p ↔ q) ↔ (p → q) ∧ (q → p) :=
  ⟨fun h => ⟨h.mp, h.mpr⟩, fun h => ⟨h.1, h.2⟩⟩
abbrev IffMeansBothImplications := definition_P022L027

theorem theorem_P022L044 (a b : ℝ) (h : a ≠ b) : 0 < |a - b| :=
  abs_pos.mpr (sub_ne_zero.mpr h)
abbrev DistinctRealsHavePositiveSeparation := theorem_P022L044

theorem theorem_P023L024 (S : Set ℕ+) (h1 : 1 ∈ S)
    (hs : ∀ n : ℕ+, n ∈ S → n + 1 ∈ S) : S = Set.univ := by
  apply Set.eq_univ_of_forall
  intro n
  exact PNat.recOn n h1 hs
abbrev PositiveNaturalInduction := theorem_P023L024

noncomputable def example_1_2_7 (n : ℕ+) : ℝ := PNat.recOn n 1 (fun _ x => x / 2 + 1)
noncomputable abbrev RecursiveSequenceExample := example_1_2_7

theorem example_P023L026 : RecursiveSequenceExample 1 = 1 := rfl
abbrev RecursiveSequenceFirstTerm := example_P023L026

theorem example_P023L027 (n : ℕ+) :
    RecursiveSequenceExample (n + 1) = RecursiveSequenceExample n / 2 + 1 := by
  exact PNat.recOn_succ n _ _
abbrev RecursiveSequenceRecurrence := example_P023L027

theorem example_P023L028 :
    RecursiveSequenceExample 2 = 3 / 2 ∧ RecursiveSequenceExample 3 = 7 / 4 := by
  constructor
  · change RecursiveSequenceExample (1 + 1) = 3 / 2
    rw [example_P023L027, example_P023L026]
    norm_num
  · change RecursiveSequenceExample (1 + 1 + 1) = 7 / 4
    rw [example_P023L027, example_P023L027, example_P023L026]
    norm_num
abbrev RecursiveSequenceNextTerms := example_P023L028

theorem example_P023L040 (n : ℕ+)
    (h : RecursiveSequenceExample n ≤ RecursiveSequenceExample (n + 1)) :
    RecursiveSequenceExample (n + 1) ≤ RecursiveSequenceExample (n + 1 + 1) := by
  rw [example_P023L027 (n + 1), example_P023L027 n]
  linarith [example_P023L027 n]
abbrev RecursiveSequenceMonotoneStep := example_P023L040

theorem example_P023L035 (n : ℕ+) :
    RecursiveSequenceExample n ≤ RecursiveSequenceExample (n + 1) := by
  induction n using PNat.recOn with
  | one => rw [example_P023L027, example_P023L026]; norm_num
  | succ n ih => exact example_P023L040 n ih
abbrev RecursiveSequenceIncreasing := example_P023L035

end Abbott.UnderstandingAnalysis.Chapter01
