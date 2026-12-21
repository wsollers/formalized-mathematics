import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Basic

namespace OSearcoid.MetricSpaces.AppendixA

/-! A.1. The index type lists the hypotheses, not the possible conclusions. -/

def p261_l17 {Index Situation : Type*} (premise : Index → Situation → Prop)
    (conclusion : Situation → Prop) : Prop :=
  ∀ situation, (∀ index, premise index situation) → conclusion situation
abbrev ProofFromAssumptions {Index Situation : Type*} := @p261_l17 Index Situation

theorem p261_l22 {Index Situation : Type*} {premise : Index → Situation → Prop}
    {conclusion : Situation → Prop} (argument : ProofFromAssumptions premise conclusion)
    (actual : Situation) (premisesHold : ∀ index, premise index actual) : conclusion actual :=
  argument actual premisesHold
abbrev ApplyProofWhenItsAssumptionsHold := @p261_l22

/-! A.2. Each connective respects replacement by propositions of the same truth value. -/

variable {P Q R S : Prop}

theorem p262_l11 (left : P ↔ R) (right : Q ↔ S) :
    ((P ∧ Q) ↔ (R ∧ S)) ∧ ((P ∨ Q) ↔ (R ∨ S)) ∧
    ((P → Q) ↔ (R → S)) ∧ ((P ↔ Q) ↔ (R ↔ S)) :=
  ⟨and_congr left right, or_congr left right, imp_congr left right, iff_congr left right⟩
abbrev ConnectivesDependOnlyOnTruthValues := @p262_l11

theorem p262_l13 (P Q : Prop) : (P ∨ ¬P) ∧ (Q ∨ ¬Q) :=
  ⟨Classical.em P, Classical.em Q⟩
abbrev BivalenceOfBothInputs := @p262_l13

theorem p262_l14 (P Q : Prop) :
    ((P ∧ Q) ↔ ¬(¬P ∨ ¬Q)) ∧ (¬(P ∧ Q) ↔ ¬P ∨ ¬Q) :=
  ⟨and_iff_not_or_not, not_and_or⟩
abbrev ConjunctionTruthAndFailure := @p262_l14

theorem p262_l15 (P Q : Prop) :
    ((P ∨ Q) ↔ ¬(¬P ∧ ¬Q)) ∧ (¬(P ∨ Q) ↔ ¬P ∧ ¬Q) :=
  ⟨or_iff_not_and_not, not_or⟩
abbrev DisjunctionTruthAndFailure := @p262_l15

theorem p262_l16 (P Q : Prop) :
    ((P → Q) ↔ (¬P ∨ Q)) ∧ (¬(P → Q) ↔ P ∧ ¬Q) :=
  ⟨imp_iff_not_or, Classical.not_imp⟩
abbrev ImplicationTruthAndFailure := @p262_l16

theorem p262_l17 (P Q : Prop) :
    ((P ↔ Q) ↔ (P ∧ Q) ∨ (¬P ∧ ¬Q)) ∧
    (¬(P ↔ Q) ↔ (P ∧ ¬Q) ∨ (¬P ∧ Q)) := by
  refine ⟨iff_iff_and_or_not_and_not, ?_⟩
  constructor
  · intro disagree
    rcases (p262_l13 P Q).1 with positive | negative
    · exact Or.inl ⟨positive, fun other => disagree ⟨fun _ => other, fun _ => positive⟩⟩
    · refine Or.inr ⟨negative, ?_⟩
      exact Classical.byContradiction fun other =>
        disagree (iff_iff_and_or_not_and_not.mpr (Or.inr ⟨negative, other⟩))
  · rintro (⟨positive, negative⟩ | ⟨negative, positive⟩) equivalent
    · exact negative (equivalent.mp positive)
    · exact negative (equivalent.mpr positive)
abbrev EquivalenceTruthAndFailure := @p262_l17

theorem p262_l21 (P Q : Prop) :
    (P ∨ Q) ↔ (P ∧ ¬Q) ∨ (¬P ∧ Q) ∨ (P ∧ Q) := by
  constructor
  · rintro (left | right)
    · exact (Classical.em Q).elim (fun both => Or.inr (Or.inr ⟨left, both⟩))
        (fun onlyLeft => Or.inl ⟨left, onlyLeft⟩)
    · exact (Classical.em P).elim (fun both => Or.inr (Or.inr ⟨both, right⟩))
        (fun onlyRight => Or.inr (Or.inl ⟨onlyRight, right⟩))
  · rintro (⟨left, _⟩ | ⟨_, right⟩ | ⟨left, _⟩)
    · exact Or.inl left
    · exact Or.inr right
    · exact Or.inl left
abbrev InclusiveOrAllowsBothInputs := @p262_l21

theorem p262_l23 : (0 : ℤ) = 1 → (2 : ℤ) = 2 := fun _ => rfl
abbrev FalseEqualityImpliesReflexiveEquality := p262_l23

theorem p262_l24 : (∀ integer : ℤ, Even integer) → ∀ integer : ℤ, Odd integer :=
  fun allEven => (Int.not_even_one (allEven 1)).elim
abbrev UniversalEvennessImpliesUniversalOddness := p262_l24

/-! A.3. The two word orders place the condition on opposite sides of the arrow. -/

def p262_l39 (condition result : Prop) : Prop := condition → result
abbrev SufficientFor := p262_l39

def p263_l03 (requirement result : Prop) : Prop := result → requirement
abbrev NecessaryFor := p263_l03

theorem p263_l04 (P Q : Prop) : (P ↔ Q) ↔ NecessaryFor P Q ∧ SufficientFor P Q :=
  ⟨fun equivalence => ⟨equivalence.mpr, equivalence.mp⟩,
   fun directions => ⟨directions.2, directions.1⟩⟩
abbrev LeftIsNecessaryAndSufficientForRight := @p263_l04

theorem p263_l08 (P Q : Prop) : (P ↔ Q) ↔ (P → Q) ∧ (Q → P) :=
  (p263_l04 P Q).trans and_comm
abbrev EquivalenceIsMutualImplication := @p263_l08

theorem p263_l10 (P Q : Prop) : (P ↔ Q) ↔ NecessaryFor Q P ∧ SufficientFor Q P :=
  p263_l08 P Q
abbrev RightIsNecessaryAndSufficientForLeft := @p263_l10

theorem p263_l12 (P Q : Prop) : (P ↔ Q) ↔ (Q ↔ P) :=
  ⟨Iff.symm, Iff.symm⟩
abbrev InterchangeEquivalentStatements := @p263_l12

theorem p263_l14 {α : Type*} (smaller larger : Set α) :
    smaller ⊆ larger ↔ ∀ element ∈ smaller, element ∈ larger :=
  Set.subset_def.to_iff
abbrev SubsetExactlyWhenMembershipTransfers := @p263_l14

end OSearcoid.MetricSpaces.AppendixA
