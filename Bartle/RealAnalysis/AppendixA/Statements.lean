import Bartle.RealAnalysis.Chapter03.Approximations
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Basic

/-! Appendix A: propositions, assignments and the three basic connectives. -/
namespace Bartle.RealAnalysis.AppendixA

abbrev p346_l45 (α : Type*) := Group α
abbrev p346_l59 := Prop

theorem p347_l03 (P : Prop) : (P ∨ ¬P) ∧ ¬(P ∧ ¬P) :=
  ⟨Classical.em P, fun h => h.2 h.1⟩

theorem p347_l05 {α : Type*} (judgment : α → Prop) {i j : α}
    (yes : judgment i) (no : ¬judgment j) : ¬∃ P : Prop, ∀ x, judgment x ↔ P := by
  rintro ⟨P, h⟩
  exact no ((h j).mpr ((h i).mp yes))

theorem p347_l08 (rain shorter : Prop) :
    ((rain ↔ True) ∧ (shorter ↔ False)) ↔ rain ∧ ¬shorter := by simp

theorem p347_l11 :
    let pairs := {p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2)}
    pairs.Infinite ∨ ¬pairs.Infinite := by
  intro pairs
  exact (p347_l03 pairs.Infinite).1

theorem p347_l13 : ¬∃ P : Prop, P ↔ ¬P := by
  rintro ⟨P, h⟩
  have hn : ¬P := fun hp => h.mp hp hp
  exact hn (h.mpr hn)

abbrev p347_l19 {α : Type*} (P : α → Prop) := ∀ x, P x
abbrev p347_l20 {α : Type*} (P : α → Prop) := ∀ x, ¬P x

theorem p347_l19_example : p347_l19 (fun _ : ℤ => (1 : ℤ) + 1 = 2) :=
  fun _ => by norm_num

theorem p347_l20_example : p347_l20 (fun _ : ℤ => (2 : ℤ) = 3) :=
  fun _ => by norm_num

theorem p347_l21 : (1 : ℤ) ^ 2 = 1 ∧ (3 : ℤ) ^ 2 ≠ 1 := by norm_num

abbrev p347_l27 := Iff

theorem p347_l28 (P Q : Prop) : (P ↔ Q) ↔ (¬P ↔ ¬Q) := not_iff_not.symm

theorem p347_l31 {α : Type*} (office : ℕ → Option α) (lincoln x : α)
    (h : office 16 = some lincoln) : x = lincoln ↔ office 16 = some x := by
  rw [h, Option.some.injEq, eq_comm]

abbrev p347_l35 := Not
theorem p347_l42 (P : Prop) : P ↔ ¬¬P := not_not.symm

abbrev p347_l45 := And
theorem p347_l52 (P Q : Prop) : P ∧ Q ↔ Q ∧ P := and_comm

abbrev p347_l53 := Or
theorem p347_l56 (P Q : Prop) : P ∧ Q → P ∨ Q := fun h => Or.inl h.1
theorem p347_l61 (P Q : Prop) : P ∨ Q ↔ Q ∨ P := or_comm

theorem p348_l03 :
    (1.4142 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41425) ∧
    ¬(2 < Real.sqrt 2 ∧ Real.sqrt 2 < 3) ∧ (2 < Real.sqrt 2 ∨ Real.sqrt 2 < 3) := by
  have h := (abs_lt.mp Chapter03.exercise_3_3_14.2.2).2
  refine ⟨⟨Real.lt_sqrt_of_sq_lt (by norm_num), by linarith⟩, ?_, Or.inr (by linarith)⟩
  intro both
  linarith [both.1]

theorem p348_l10 (P Q : Prop) : ¬(P ∧ Q) ↔ ¬P ∨ ¬Q := not_and_or
theorem p348_l11 (P Q : Prop) : ¬(P ∨ Q) ↔ ¬P ∧ ¬Q := not_or

theorem p348_l15 {α β : Type*} [OfNat α 2] (x : α) (y : β) (A : Set β) :
    ¬(x = 2 ∧ y ∈ A) ↔ x ≠ 2 ∨ y ∉ A := p348_l10 _ _

abbrev GroupLawStructure := @p346_l45
abbrev StatementSort := @p346_l59
abbrev ExclusiveTruthAlternatives := @p347_l03
abbrev OpinionDependsOnObserver := @p347_l05
abbrev EmpiricalTruthAssignments := @p347_l08
abbrev TwinPrimeBivalence := @p347_l11
abbrev NoSelfNegatingStatement := @p347_l13
abbrev TrueOnAllAssignments := @p347_l19
abbrev FalseOnAllAssignments := @p347_l20
abbrev IntegerAdditionTautology := @p347_l19_example
abbrev DistinctNumeralsContradiction := @p347_l20_example
abbrev VariableSquareTruthValues := @p347_l21
abbrev LogicalEquivalence := @p347_l27
abbrev EquivalencePreservesFalsity := @p347_l28
abbrev OfficeHolderIdentification := @p347_l31
abbrev StatementNegation := @p347_l35
abbrev DoubleNegationPrinciple := @p347_l42
abbrev StatementConjunction := @p347_l45
abbrev ExchangeConjuncts := @p347_l52
abbrev InclusiveDisjunction := @p347_l53
abbrev BothSatisfyDisjunction := @p347_l56
abbrev ExchangeDisjuncts := @p347_l61
abbrev RootTwoTruthContrast := @p348_l03
abbrev NegatedConjunction := @p348_l10
abbrev NegatedDisjunction := @p348_l11
abbrev EqualityOrMembershipFailure := @p348_l15

end Bartle.RealAnalysis.AppendixA
