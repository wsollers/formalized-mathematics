import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Inclusion
import Mathlib.Data.Set.Restrict

/-! Functions, graphs, images, restrictions, and projections. -/
namespace Halmos.NaiveSetTheory.Section08

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

abbrev definition_P038L004 := α → β
abbrev FunctionFromTo := @definition_P038L004

theorem FunctionGraphBridge (R : Set (α × β)) :
    (∃ f : α → β, ∀ x y, (x, y) ∈ R ↔ f x = y) ↔ ∀ x, ∃! y, (x, y) ∈ R := by
  classical
  constructor
  · rintro ⟨f, h⟩ x
    exact ⟨f x, (h x (f x)).mpr rfl, fun y hy => ((h x y).mp hy).symm⟩
  · intro h
    refine ⟨fun x => (h x).choose, fun x y => ?_⟩
    exact ⟨fun hy => ((h x).choose_spec.2 y hy).symm,
      fun he => he ▸ (h x).choose_spec.1⟩

abbrev notation_P038L010 (f : α → β) (x : α) := f x
abbrev FunctionValue := @notation_P038L010

abbrev definition_P038L020 := α → β
abbrev FunctionSet := @definition_P038L020

abbrev notation_P038L024 (f : α → β) := Set.univ.graphOn f
abbrev FunctionGraph := @notation_P038L024

abbrev prose_candidate_P039L012 := @Function.Surjective α β
abbrev OntoFunction := @prose_candidate_P039L012

abbrev definition_P039L013 := @Set.image α β
abbrev DirectImage := @definition_P039L013

theorem theorem_P039L022 (f : α → β) : f '' Set.univ = Set.range f ∧
    (f '' Set.univ = Set.univ ↔ Function.Surjective f) :=
  ⟨Set.image_univ, Set.image_univ ▸ Set.range_eq_univ⟩
abbrev ImageOfDomainIsRange := @theorem_P039L022

abbrev prose_candidate_P039L024 {X Y : Set α} (h : X ⊆ Y) := Set.inclusion h
abbrev InclusionMap := @prose_candidate_P039L024

theorem theorem_P039L028 {X Y : Set α} (h : X ⊆ Y) :
    ∃! f : X → Y, ∀ x, (f x).val = x.val := by
  refine ⟨Set.inclusion h, fun _ => rfl, ?_⟩
  intro f hf
  exact funext fun x => Subtype.ext (hf x)
abbrev InclusionMapExistsUnique := @theorem_P039L028

abbrev prose_candidate_P039L034 := @id α
abbrev IdentityMap := @prose_candidate_P039L034

abbrev definition_P039L039 (X : Set α) (f : α → β) := X.restrict f
abbrev FunctionRestriction := @definition_P039L039

theorem theorem_P040L009 (f : α → β) (X : Set α) : Set.range (X.restrict f) = f '' X :=
  Set.range_restrict f X
abbrev RestrictionRangeIsImage := @theorem_P040L009

theorem theorem_P040L010 {X Y : Set α} (h : X ⊆ Y) :
    Subtype.val ∘ Set.inclusion h = X.restrict (id : α → α) := rfl
abbrev InclusionIsRestrictedIdentity := @theorem_P040L010

abbrev prose_candidate_P040L013 := @Prod.fst α β
abbrev FirstProjectionMap := @prose_candidate_P040L013

theorem theorem_P040L013O02 : Function.Surjective (Prod.fst : α × β → α) ↔ IsEmpty α ∨ Nonempty β := by
  classical
  constructor
  · intro h
    by_cases ha : Nonempty α
    · obtain ⟨a⟩ := ha
      obtain ⟨p, _⟩ := h a
      exact Or.inr ⟨p.2⟩
    · exact Or.inl ⟨fun a => ha ⟨a⟩⟩
  · intro h a
    rcases h with ha | hb
    · exact (ha.false a).elim
    · obtain ⟨b⟩ := hb
      exact ⟨(a, b), rfl⟩
abbrev FirstProjectionOntoIff := @theorem_P040L013O02

abbrev definition_P040L016 := @Prod.snd α β
abbrev SecondProjectionMap := @definition_P040L016

theorem theorem_P040L017 : Function.Surjective (Prod.snd : α × β → β) ↔ IsEmpty β ∨ Nonempty α := by
  classical
  constructor
  · intro h
    by_cases hb : Nonempty β
    · obtain ⟨b⟩ := hb
      obtain ⟨p, _⟩ := h b
      exact Or.inr ⟨p.1⟩
    · exact Or.inl ⟨fun b => hb ⟨b⟩⟩
  · intro h b
    rcases h with hb | ha
    · exact (hb.false b).elim
    · obtain ⟨a⟩ := ha
      exact ⟨(a, b), rfl⟩
abbrev SecondProjectionOntoIff := @theorem_P040L017

theorem theorem_P040L018 :
    Set.range (Prod.fst : α × β → α) = Prod.fst '' (Set.univ : Set (α × β)) ∧
    Set.range (Prod.snd : α × β → β) = Prod.snd '' (Set.univ : Set (α × β)) :=
  ⟨Set.image_univ.symm, Set.image_univ.symm⟩
abbrev ProjectionMapRangesEqualCoordinateSets := @theorem_P040L018

end Halmos.NaiveSetTheory.Section08
