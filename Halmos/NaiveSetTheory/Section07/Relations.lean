import Mathlib.Data.Set.Prod
import Mathlib.Order.RelClasses

/-! Relations and their coordinate projections. -/
namespace Halmos.NaiveSetTheory.Section07

universe u v
variable {α : Type u} {β : Type v}

abbrev prose_candidate_P034L027 := Set (α × β)
abbrev BinaryRelation := @prose_candidate_P034L027

abbrev notation_P035L008 (R : Set (α × β)) (x : α) (y : β) := (x, y) ∈ R
abbrev Relates := @notation_P035L008

theorem prose_candidate_P035L012 : ∀ p ∈ (∅ : Set (α × β)), ∃ x y, p = (x, y) :=
  fun _ h => h.elim
abbrev EmptyIsRelation := @prose_candidate_P035L012

theorem theorem_P035L014 (X : Set α) (Y : Set β) : ∀ p ∈ X ×ˢ Y, ∃ x y, p = (x, y) :=
  fun p _ => ⟨p.1, p.2, rfl⟩
abbrev ProductIsRelation := @theorem_P035L014

abbrev definition_P035L015 (X : Set α) := (fun x => (x, x)) '' X
abbrev EqualityRelation := @definition_P035L015

theorem EqualityRelationBridge (X : Set α) : EqualityRelation X = Set.diagonal α ∩ X ×ˢ X :=
  Set.diag_image X

def definition_P035L019 (X : Set α) : Set (α × Set α) := {p | p.1 ∈ X ∧ p.2 ⊆ X ∧ p.1 ∈ p.2}
abbrev BoundedMembershipRelation := @definition_P035L019

abbrev definition_P035L026 (R : Set (α × β)) := Prod.fst '' R
abbrev RelationDomain := @definition_P035L026

abbrev definition_P035L026O02 (R : Set (α × β)) := Prod.snd '' R
abbrev RelationRange := @definition_P035L026O02

theorem theorem_P035L038 : RelationDomain (∅ : Set (α × β)) = ∅ ∧ RelationRange (∅ : Set (α × β)) = ∅ :=
  ⟨Set.image_empty _, Set.image_empty _⟩
abbrev EmptyRelationDomainAndRange := @theorem_P035L038

theorem theorem_P035L038O02 (X : Set α) (Y : Set β) :
    (Y.Nonempty → RelationDomain (X ×ˢ Y) = X) ∧ (Y = ∅ → RelationDomain (X ×ˢ Y) = ∅) := by
  exact ⟨Set.fst_image_prod X, fun h => by simp [h, RelationDomain, definition_P035L026]⟩
abbrev ProductRelationDomain := @theorem_P035L038O02

theorem theorem_P035L039 (X : Set α) (Y : Set β) :
    (X.Nonempty → RelationRange (X ×ˢ Y) = Y) ∧ (X = ∅ → RelationRange (X ×ˢ Y) = ∅) := by
  exact ⟨fun h => Set.snd_image_prod h Y, fun h => by simp [h, RelationRange, definition_P035L026O02]⟩
abbrev ProductRelationRange := @theorem_P035L039

theorem theorem_P035L039O02 (X : Set α) : RelationDomain (EqualityRelation X) = X ∧
    RelationRange (EqualityRelation X) = X := by
  simp [RelationDomain, definition_P035L026, RelationRange, definition_P035L026O02,
    EqualityRelation, definition_P035L015, Set.image_image]
abbrev EqualityRelationDomainAndRange := @theorem_P035L039O02

theorem theorem_P035L040 (X : Set α) : RelationDomain (BoundedMembershipRelation X) = X ∧
    RelationRange (BoundedMembershipRelation X) = 𝒫 X \ {∅} := by
  constructor
  · ext x
    constructor
    · rintro ⟨⟨y, A⟩, hy, rfl⟩; exact hy.1
    · intro hx
      exact ⟨(x, {x}), ⟨hx, Set.singleton_subset_iff.mpr hx, Set.mem_singleton x⟩, rfl⟩
  · ext A
    constructor
    · rintro ⟨⟨x, B⟩, hx, rfl⟩
      exact ⟨hx.2.1, fun h => (Set.nonempty_iff_ne_empty.mp ⟨x, hx.2.2⟩) (Set.mem_singleton_iff.mp h)⟩
    · rintro ⟨hA, hn⟩
      have hne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr (by simpa using hn)
      obtain ⟨x, hx⟩ := hne
      exact ⟨(x, A), ⟨hA hx, hA, hx⟩, rfl⟩
abbrev MembershipRelationDomainAndRange := @theorem_P035L040

abbrev definition_P035L044 (R : Set (α × β)) (X : Set α) (Y : Set β) := R ⊆ X ×ˢ Y
abbrev RelationFromTo := @definition_P035L044

theorem theorem_P035L044O02 (R : Set (α × β)) (X : Set α) (Y : Set β) (h : R ⊆ X ×ˢ Y) :
    RelationDomain R ⊆ X ∧ RelationRange R ⊆ Y :=
  ⟨fun _ ⟨_, hp, he⟩ => he ▸ (h hp).1, fun _ ⟨_, hp, he⟩ => he ▸ (h hp).2⟩
abbrev RelationBoundsItsDomainAndRange := @theorem_P035L044O02

abbrev definition_P035L049 := @Std.Refl α
abbrev ReflexiveRelation := @definition_P035L049

abbrev prose_candidate_P035L050 := @Std.Symm α
abbrev SymmetricRelation := @prose_candidate_P035L050

abbrev definition_P035L050O02 := IsTrans α
abbrev TransitiveRelation := @definition_P035L050O02

theorem exercise_P035L051 : ∃ r : Fin 1 → Fin 1 → Prop,
    Std.Symm r ∧ IsTrans (Fin 1) r ∧ ¬ Std.Refl r := by
  refine ⟨fun _ _ => False, ⟨fun _ _ h => h⟩, ⟨fun _ _ _ h _ => h⟩, ?_⟩
  intro h; exact h.refl 0
abbrev ReflexivityIndependent := @exercise_P035L051

theorem exercise_P035L051O02 : ∃ r : Fin 2 → Fin 2 → Prop,
    Std.Refl r ∧ IsTrans (Fin 2) r ∧ ¬ Std.Symm r := by
  refine ⟨(· ≤ ·), inferInstance, inferInstance, ?_⟩
  intro h
  have hn : (1 : Fin 2) ≤ 0 := h.symm 0 1 (by decide : (0 : Fin 2) ≤ 1)
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hn
abbrev SymmetryIndependent := @exercise_P035L051O02

theorem exercise_P035L051O03 : ∃ r : Fin 3 → Fin 3 → Prop,
    Std.Refl r ∧ Std.Symm r ∧ ¬ IsTrans (Fin 3) r := by
  refine ⟨fun x y => x.val ≤ y.val + 1 ∧ y.val ≤ x.val + 1,
    ⟨fun x => ⟨Nat.le_succ _, Nat.le_succ _⟩⟩, ⟨fun _ _ h => h.symm⟩, ?_⟩
  intro h
  have hn := h.trans 0 1 2 (by decide) (by decide)
  exact (by decide : ¬ ((0 : Fin 3).val ≤ (2 : Fin 3).val + 1 ∧
    (2 : Fin 3).val ≤ (0 : Fin 3).val + 1)) hn
abbrev TransitivityIndependent := @exercise_P035L051O03

end Halmos.NaiveSetTheory.Section07
