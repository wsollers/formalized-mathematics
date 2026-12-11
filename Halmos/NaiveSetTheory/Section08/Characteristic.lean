import Halmos.NaiveSetTheory.Section08.Functions
import Mathlib.SetTheory.ZFC.Basic

/-! The source's small sets and Boolean characteristic functions. -/
namespace Halmos.NaiveSetTheory.Section08

universe u v
variable {α : Type u} {β : Type v}

abbrev definition_P040L042 : ZFSet.{u} := ∅
abbrev Zero := @definition_P040L042

abbrev definition_P040L044 : ZFSet.{u} := {Zero}
abbrev One := @definition_P040L044

abbrev definition_P040L046 : ZFSet.{u} := {Zero, One}
abbrev Two := @definition_P040L046

theorem theorem_P041L007 :
    (∀ x : ZFSet.{u}, x ∉ Zero) ∧ (∀ x : ZFSet.{u}, x ∈ One ↔ x = Zero) ∧
    (∀ x : ZFSet.{u}, x ∈ Two ↔ x = Zero ∨ x = One) ∧ (Zero : ZFSet.{u}) ≠ One := by
  refine ⟨ZFSet.notMem_empty, fun _ => ZFSet.mem_singleton, fun _ => ZFSet.mem_pair, ?_⟩
  intro h
  have hm : (Zero : ZFSet.{u}) ∈ One := ZFSet.mem_singleton.mpr rfl
  rw [← h] at hm
  exact ZFSet.notMem_empty _ hm
abbrev ZeroOneTwoSizes := @theorem_P041L007

theorem TwoAsBoolBridge : Nonempty (Bool ≃ {z : ZFSet.{u} // z ∈ Two}) := by
  let f : Bool → {z : ZFSet.{u} // z ∈ Two} := fun b =>
    ⟨if b then One else Zero, by cases b <;> simp [Two, definition_P040L046]⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro b c h
    cases b <;> cases c
    · rfl
    · exact (ZeroOneTwoSizes.2.2.2 (congrArg Subtype.val h)).elim
    · exact (ZeroOneTwoSizes.2.2.2 (congrArg Subtype.val h).symm).elim
    · rfl
  · rintro ⟨z, hz⟩
    rcases ZFSet.mem_pair.mp hz with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

noncomputable abbrev definition_P041L010 (A : Set α) : α → Bool := by
  classical
  exact A.piecewise (fun _ => true) (fun _ => false)
noncomputable abbrev CharacteristicFunction := @definition_P041L010

theorem theorem_P041L013 : Function.Bijective (CharacteristicFunction : Set α → α → Bool) := by
  classical
  constructor
  · intro A B h
    ext x
    have hx := congrFun h x
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
      simp_all [CharacteristicFunction, definition_P041L010, Set.piecewise]
  · intro f
    refine ⟨{x | f x = true}, ?_⟩
    funext x
    cases hx : f x <;> simp [CharacteristicFunction, definition_P041L010, Set.piecewise, hx]
abbrev CharacteristicFunctionsCorrespondToSubsets := @theorem_P041L013

abbrev notation_P041L017 (f : α → β) := fun x => f x
abbrev FunctionAssignmentNotation := @notation_P041L017

theorem exercise_P041L022 : ∃! f : Empty → β, FunctionGraph f = ∅ := by
  refine ⟨Empty.elim, ?_, ?_⟩
  · ext p; exact p.1.elim
  · intro f _; exact funext fun x => x.elim
abbrev FunctionsFromEmpty := @exercise_P041L022

theorem exercise_P041L023 [Nonempty α] : ¬ Nonempty (α → Empty) := by
  rintro ⟨f⟩
  obtain ⟨x⟩ := ‹Nonempty α›
  exact (f x).elim
abbrev NoFunctionsToEmptyFromNonempty := @exercise_P041L023

end Halmos.NaiveSetTheory.Section08
