import Halmos.NaiveSetTheory.Section08.Functions
import Mathlib.Data.Setoid.Partition

/-! Quotients, fibers, and injectivity. -/
namespace Halmos.NaiveSetTheory.Section08

universe u v
variable {α : Type u} {β : Type v}

abbrev prose_candidate_P040L022 (r : Setoid α) := Quotient.mk r
abbrev CanonicalQuotientMap := @prose_candidate_P040L022

theorem CanonicalQuotientMapBridge (r : Setoid α) (x : α) :
    (r.quotientEquivClasses (CanonicalQuotientMap r x) : Set α) = {y | r y x} :=
  Setoid.quotientEquivClasses_mk_eq r x

theorem theorem_P040L022O02 (r : Setoid α) : Function.Surjective (CanonicalQuotientMap r) := by
  intro q
  induction q using Quotient.ind with
  | _ x => exact ⟨x, rfl⟩
abbrev CanonicalQuotientMapOnto := @theorem_P040L022O02

abbrev definition_P040L024 := @Setoid.ker α β
abbrev FunctionKernelRelation := @definition_P040L024

theorem theorem_P040L025 (f : α → β) : Equivalence (FunctionKernelRelation f).r := (Setoid.ker f).iseqv
abbrev FunctionKernelIsEquivalence := @theorem_P040L025

abbrev definition_P040L026 (f : α → β) (y : β) := f ⁻¹' {y}
abbrev FunctionFiber := @definition_P040L026

theorem theorem_P040L028 (f : α → β) (hf : Function.Surjective f) (y : β) :
    (FunctionFiber f y).Nonempty ∧ FunctionFiber f y ∈ (Setoid.ker f).classes := by
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩
abbrev OntoFibersAreClasses := @theorem_P040L028

theorem theorem_P040L029 (f : α → β) (hf : Function.Surjective f) :
    ∃ g : β → (Setoid.ker f).classes,
      (∀ y, (g y).val = FunctionFiber f y) ∧ Function.Surjective g := by
  refine ⟨fun y => ⟨FunctionFiber f y, (OntoFibersAreClasses f hf y).2⟩, fun _ => rfl, ?_⟩
  rintro ⟨S, x, rfl⟩
  exact ⟨f x, rfl⟩
abbrev FiberMapOntoQuotient := @theorem_P040L029

theorem theorem_P040L030 (f : α → β) (hf : Function.Surjective f) :
    Function.Injective (FunctionFiber f) := by
  intro y z h
  obtain ⟨x, hx⟩ := hf y
  have hy : x ∈ FunctionFiber f y := hx
  have hz : x ∈ FunctionFiber f z := h ▸ hy
  exact hx.symm.trans hz
abbrev DistinctFibersOfOntoFunction := @theorem_P040L030

abbrev definition_P040L032 := @Function.Injective α β
abbrev OneToOneFunction := @definition_P040L032

theorem prose_candidate_P040L033 {X Y : Set α} (h : X ⊆ Y) : Function.Injective (Set.inclusion h) :=
  Set.inclusion_injective h
abbrev InclusionIsOneToOne := @prose_candidate_P040L033

theorem exercise_P040L034 :
    (Function.Injective (Prod.fst : α × β → α) ↔ IsEmpty α ∨ Subsingleton β) ∧
    (Function.Injective (Prod.snd : α × β → β) ↔ IsEmpty β ∨ Subsingleton α) := by
  classical
  constructor
  · constructor
    · intro h
      by_cases ha : Nonempty α
      · obtain ⟨a⟩ := ha
        exact Or.inr ⟨fun b c => congrArg Prod.snd (h (show (a, b).1 = (a, c).1 from rfl))⟩
      · exact Or.inl ⟨fun a => ha ⟨a⟩⟩
    · intro h p q hpq
      rcases h with ha | hb
      · exact (ha.false p.1).elim
      · exact Prod.ext hpq (hb.elim _ _)
  · constructor
    · intro h
      by_cases hb : Nonempty β
      · obtain ⟨b⟩ := hb
        exact Or.inr ⟨fun a c => congrArg Prod.fst (h (show (a, b).2 = (c, b).2 from rfl))⟩
      · exact Or.inl ⟨fun b => hb ⟨b⟩⟩
    · intro h p q hpq
      rcases h with hb | ha
      · exact (hb.false p.2).elim
      · exact Prod.ext (ha.elim _ _) hpq
abbrev ProjectionOneToOneCases := @exercise_P040L034

end Halmos.NaiveSetTheory.Section08
