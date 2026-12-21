import Mathlib.Computability.Halting
import Mathlib.Data.Int.Order.Basic
import Mathlib.Logic.Nonempty

namespace OSearcoid.MetricSpaces.AppendixA

variable {α Color : Type*} {property : α → Prop} {conclusion : Prop}

/-! A.10. A proof of existence need not supply a computable solution. -/

theorem p266_l09 (property : α → Prop) :
    (∃ candidate, property candidate) ↔ ¬∀ candidate, ¬property candidate :=
  not_forall_not.symm
abbrev ExistenceNegatesUniversalFailure := @p266_l09

theorem p266_l12 (proposed : ℤ) :
    ∃ condition : ℤ → Prop, (∃ candidate, condition candidate) ∧ ¬condition proposed ∧
      ∃ first second, condition first ∧ condition second ∧ first ≠ second := by
  refine ⟨fun candidate => proposed < candidate, ⟨proposed + 1, by omega⟩,
    lt_irrefl proposed, proposed + 1, proposed + 2, ?_, ?_, ?_⟩ <;> omega
abbrev ExistenceNeedNotSingleOutAnyProposedWitness := @p266_l12

open Nat.Partrec (Code)
open Nat.Partrec.Code (eval)

def answersHaltingAtZero (answers : Code → Bool) : Prop :=
  ∀ program, answers program = true ↔ (eval program 0).Dom

theorem p266_l15 :
    (∃ answers, answersHaltingAtZero answers) ∧
    ¬ ∃ answers, answersHaltingAtZero answers ∧ Computable answers := by
  classical
  constructor
  · refine ⟨fun program => decide ((eval program 0).Dom), ?_⟩
    intro program
    exact Bool.decide_iff _
  · rintro ⟨answers, correct, algorithm⟩
    apply ComputablePred.halting_problem 0
    refine ComputablePred.computable_iff.mpr ⟨answers, algorithm, ?_⟩
    exact funext fun program => propext (correct program).symm
abbrev AHaltingAnswerFunctionExistsButNoneIsComputable := p266_l15

theorem p266_l20 (existence : ∃ candidate, property candidate)
    (argument : ∀ fixedWitness, property fixedWitness → conclusion) : conclusion :=
  existence.elim argument
abbrev ReasonWithAFreshWitnessForAnIndependentConclusion := @p266_l20

theorem p266_l23 (existence : ∃ candidate, property candidate) :
    property (Classical.choose existence) :=
  Classical.choose_spec existence
abbrev AFixedClassicalChoiceSatisfiesThePredicate := @p266_l23

/-! A.11. Hypothetical reasoning leaves the existence premise to be discharged. -/

theorem p266_l28 (property : α → Prop) (conclusion : Prop) :
    ((∃ candidate, property candidate) → conclusion) ↔
      ∀ candidate, property candidate → conclusion :=
  ⟨fun conditional candidate satisfies => conditional ⟨candidate, satisfies⟩,
   fun argument existence => p266_l20 existence argument⟩
abbrev DischargeAWitnessAssumptionAsAnExistentialPremise := @p266_l28

theorem p266_l30 (property : α → Prop) :
    Nonempty {candidate // property candidate} ↔ ∃ candidate, property candidate :=
  nonempty_subtype
abbrev WitnessSubtypeIsInhabitedExactlyWhenASolutionExists := @p266_l30

theorem p266_l32 (α : Type*) (conclusion : Prop) :
    ∃ condition : α → Prop, (∀ candidate, condition candidate → conclusion) ∧
      ¬∃ candidate, condition candidate :=
  ⟨fun _ => False, fun _ impossible => impossible.elim,
   fun ⟨_, impossible⟩ => impossible⟩
abbrev AConditionalArgumentAloneNeedNotSupplyAWitness := @p266_l32

theorem p266_l33 (colony : Set α) (martian healthy livesInConamara : α → Prop)
    (color : α → Color) (blue : Color) (occupied : colony.Nonempty)
    (description : ∀ member ∈ colony, martian member ∧ color member = blue ∧
      healthy member ∧ livesInConamara member) :
    ∃ resident ∈ colony, martian resident ∧ color resident = blue ∧
      healthy resident ∧ livesInConamara resident := by
  obtain ⟨resident, belongs⟩ := occupied
  exact ⟨resident, belongs, description resident belongs⟩
abbrev ChooseAResidentOfTheHypotheticalBlueColony := @p266_l33

theorem p266_l35 (martian : α → Prop) (color : α → Color) (blue green : Color)
    (distinct : blue ≠ green) (allGreen : ∀ resident, martian resident → color resident = green) :
    ¬ ∃ resident, martian resident ∧ color resident = blue := by
  rintro ⟨resident, fromMars, isBlue⟩
  exact distinct (isBlue.symm.trans (allGreen resident fromMars))
abbrev UniversalGreenColorExcludesABlueWitness := @p266_l35

end OSearcoid.MetricSpaces.AppendixA
