import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! §1.1. The letters in the table are propositional variables, not historical assertions. -/

namespace Zoerich.MathematicalAnalysis1.Chapter01

noncomputable section

abbrev p022_l08 (A B : Prop) : Prop × Prop × Prop × Prop × Prop :=
  (¬ A, A ∧ B, A ∨ B, A → B, A ↔ B)

theorem table_1_1 (L P G : Prop) :
    ((L → P) ↔ (¬ L ∨ P)) ∧ ((L ↔ P) ↔ ((L → P) ∧ (P → L))) ∧
    (((L → P) ∧ ¬ P) → ¬ L) ∧ (¬ ((L ↔ G) ∨ (P ↔ G)) ↔ ¬ (L ↔ G) ∧ ¬ (P ↔ G)) :=
  ⟨imp_iff_not_or, iff_iff_implies_and_implies, fun h l => h.2 (h.1 l), not_or⟩

theorem p023_l17 (A B C D : Prop) :
    ((¬ A ∧ B ∨ C → D) ↔ ((((¬ A) ∧ B) ∨ C) → D)) ∧
    ((A ∨ B → C) ↔ ((A ∨ B) → C)) ∧
    ¬ (((True ∨ False) → False) ↔ (True ∨ (False → False))) :=
  ⟨Iff.rfl, Iff.rfl, by simp⟩

theorem p023_l30 (A B : Prop) :
    ((A ↔ B) ↔ (A → B) ∧ (B → A)) ∧ (A ∧ B → A ∨ B) :=
  ⟨iff_iff_implies_and_implies, fun h => Or.inl h.1⟩

theorem p023_l44 (x : ℝ) : x ^ 2 - 3*x + 2 = 0 ↔ x = 1 ∨ x = 2 := by
  rw [show x ^ 2 - 3*x + 2 = (x-1)*(x-2) by ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem p023_l50 (P : ℕ → Prop) (n : ℕ) (h : ∀ i < n, P i → P (i+1)) (a : P 0) : P n := by
  induction n with
  | zero => exact a
  | succ n ih => exact h n (Nat.lt_succ_self _) (ih fun i hi => h i (Nat.lt_succ_of_lt hi))

theorem p024_l06 (A B : Prop) (h : A) (f : A → B) : B := f h

theorem p024_l08 (A : Prop) : (A ∨ ¬ A) ∧ (¬ ¬ A ↔ A) := ⟨Classical.em A, not_not⟩

def p024_l26 (f : ℝ → ℝ) (n : ℕ) (tag width : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, f (tag (i+1)) * width (i+1)

def p024_l15 (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  a ≤ b ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (x ξ : ℕ → ℝ),
    x 0 = a → x n = b →
    (∀ i < n, x i < x (i+1) ∧ x (i+1) - x i < δ ∧ ξ (i+1) ∈ Set.Icc (x i) (x (i+1))) →
    |p024_l26 f n ξ (fun i => x i - x (i-1)) - I| < ε

abbrev p024_l40 (A B C : Prop) := (A → B) ∧ (B → C)

def p025_l24 (a b : Bool) := (!a, a && b, a || b, !a || b)

theorem exercise_1_1_1 (a b : Bool) :
    (p025_l24 a b).1 = decide (¬ a = true) ∧
    (p025_l24 a b).2.1 = decide (a = true ∧ b = true) ∧
    (p025_l24 a b).2.2.1 = decide (a = true ∨ b = true) ∧
    (p025_l24 a b).2.2.2 = decide (a = true → b = true) ∧
    (p025_l24 false b).2.2.2 = true := by
  cases a <;> cases b <;> decide

theorem exercise_1_1_2_a (A B : Prop) : ¬ (A ∧ B) ↔ ¬ A ∨ ¬ B := not_and_or

theorem exercise_1_1_2_b (A B : Prop) : ¬ (A ∨ B) ↔ ¬ A ∧ ¬ B := not_or

theorem exercise_1_1_2_c (A B : Prop) : (A → B) ↔ (¬ B → ¬ A) := not_imp_not.symm

theorem exercise_1_1_2_d (A B : Prop) : (A → B) ↔ ¬ A ∨ B := imp_iff_not_or

theorem exercise_1_1_2_e (A B : Prop) : ¬ (A → B) ↔ A ∧ ¬ B := Classical.not_imp

abbrev LogicalConnectives := @p022_l08
abbrev TableOneOne := @table_1_1
abbrev PrecedenceMatters := @p023_l17
abbrev NecessaryAndSufficient := @p023_l30
abbrev QuadraticAlternatives := @p023_l44
abbrev FiniteImplicationChain := @p023_l50
abbrev ModusPonens := @p024_l06
abbrev ClassicalAlternatives := @p024_l08
abbrev TaggedSum := @p024_l26
abbrev TaggedIntegralNotation := @p024_l15
abbrev AdjacentImplications := @p024_l40
abbrev TruthTableRows := @p025_l24
abbrev CheckTruthTables := @exercise_1_1_1
abbrev NegatedConjunction := @exercise_1_1_2_a
abbrev NegatedDisjunction := @exercise_1_1_2_b
abbrev Contraposition := @exercise_1_1_2_c
abbrev MaterialImplication := @exercise_1_1_2_d
abbrev NegatedImplication := @exercise_1_1_2_e

end

end Zoerich.MathematicalAnalysis1.Chapter01
