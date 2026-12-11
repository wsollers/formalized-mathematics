import Halmos.NaiveSetTheory.Section07.Relations
import Mathlib.Data.Rel
import Mathlib.Data.Set.Function

/-! Function composition and Mathlib's set relations. -/
namespace Halmos.NaiveSetTheory.Section10

universe u v w z
variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type z}

abbrev definition_P048L008 := @Function.comp α β γ
abbrev FunctionComposition := @definition_P048L008

theorem theorem_P048L016 : ∃ (f g : Fin 2 → Fin 2) (X Y Z : Set (Fin 2)),
    f '' X ⊆ Y ∧ g '' Y ⊆ Z ∧ ¬ g '' Y ⊆ X := by
  refine ⟨fun _ => 0, fun _ => 1, {0}, {0}, {1}, ?_⟩
  simp
abbrev CompositionCompatibilityIsDirectional := @theorem_P048L016

theorem prose_candidate_P048L019 : ∃ f g : Fin 2 → Fin 2, g ∘ f ≠ f ∘ g := by
  refine ⟨fun _ => 0, fun _ => 1, ?_⟩
  intro h
  exact (by decide : (1 : Fin 2) ≠ 0) (congrFun h 0)
abbrev FunctionCompositionNotCommutative := @prose_candidate_P048L019

theorem theorem_P048L022 (f : α → β) (g : β → γ) (h : γ → δ) : h ∘ (g ∘ f) = (h ∘ g) ∘ f := rfl
abbrev FunctionCompositionAssociative := @theorem_P048L022

theorem theorem_P048L025 (f : α → β) (g : β → γ) (C : Set γ) : (g ∘ f) ⁻¹' C = f ⁻¹' (g ⁻¹' C) := rfl
abbrev InverseImageOfComposite := @theorem_P048L025

abbrev definition_P048L033 := @SetRel.inv α β
abbrev ConverseRelation := @definition_P048L033

theorem prose_candidate_P048L035 (X A : Set α) (x : α) :
    (A, x) ∈ SetRel.inv (Section07.BoundedMembershipRelation X) ↔ A ⊆ X ∧ x ∈ A :=
  ⟨fun h => h.2, fun h => ⟨h.1 h.2, h⟩⟩
abbrev MembershipConverseIsContaining := @prose_candidate_P048L035

theorem RelationCoordinatesBridge (R : SetRel α β) : R.dom = Prod.fst '' R ∧ R.cod = Prod.snd '' R := by
  constructor <;> ext x <;> simp [SetRel.dom, SetRel.cod, Set.mem_image]

theorem theorem_P048L037 (R : SetRel α β) : R.inv.dom = R.cod ∧ R.inv.cod = R.dom := ⟨rfl, rfl⟩
abbrev ConverseSwapsDomainAndRange := @theorem_P048L037

theorem theorem_P048L038 (f : α → β) (x : α) (y : β) :
    ((y, x) ∈ SetRel.inv (Set.univ.graphOn f) ↔ f x = y) ∧ (f x = y ↔ x ∈ f ⁻¹' {y}) := by
  simp [Set.mem_graphOn]
abbrev ConverseFunctionGraphAndSingletonPreimage := @theorem_P048L038

abbrev definition_P048L040 (S : SetRel β γ) (R : SetRel α β) := R.comp S
abbrev RelationComposition := @definition_P048L040

theorem exercise_P049L013 (R S : SetRel α α) :
    (∀ x y, (x, y) ∈ R.inv ↔ (y, x) ∈ R) ∧
    (∀ x y, (x, y) ∈ S.inv ↔ (y, x) ∈ S) ∧
    (∀ x z, (x, z) ∈ S.comp R ↔ ∃ y, (x, y) ∈ S ∧ (y, z) ∈ R) ∧
    (∀ x z, (x, z) ∈ S.inv.comp R.inv ↔ ∃ y, (y, x) ∈ S ∧ (z, y) ∈ R) :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
abbrev KinshipRelationExpressionQuery := @exercise_P049L013

theorem theorem_P049L014 (f : α → β) (g : β → γ) :
    SetRel.comp (Set.univ.graphOn f) (Set.univ.graphOn g) = Set.univ.graphOn (g ∘ f) := by
  ext ⟨x, z⟩
  simp [SetRel.mem_comp, Set.mem_graphOn, Function.comp_def]
abbrev FunctionCompositionIsRelationComposition := @theorem_P049L014

theorem theorem_P049L019 : ∃ R S : SetRel (Fin 2) (Fin 2), R.comp S ≠ S.comp R := by
  obtain ⟨f, g, hn⟩ := FunctionCompositionNotCommutative
  refine ⟨Set.univ.graphOn f, Set.univ.graphOn g, ?_⟩
  intro h
  rw [FunctionCompositionIsRelationComposition, FunctionCompositionIsRelationComposition] at h
  exact hn (Set.graphOn_univ_inj.mp h)
abbrev RelationCompositionNotCommutative := @theorem_P049L019

theorem theorem_P049L019O02 (R : SetRel α β) (S : SetRel β γ) (T : SetRel γ δ) :
    (R.comp S).comp T = R.comp (S.comp T) := SetRel.comp_assoc R S T
abbrev RelationCompositionAssociative := @theorem_P049L019O02

theorem theorem_P049L019O03 (R : SetRel α β) (S : SetRel β γ) :
    (R.comp S).inv = S.inv.comp R.inv := SetRel.inv_comp R S
abbrev ConverseOfComposite := @theorem_P049L019O03

theorem prose_candidate_P049L022 (R : SetRel α α) : R.comp SetRel.id = R ∧ SetRel.id.comp R = R :=
  ⟨SetRel.comp_id R, SetRel.id_comp R⟩
abbrev IdentityRelationIsCompositionUnit := @prose_candidate_P049L022

theorem prose_candidate_P049L024 (R : SetRel α β) :
    (SetRel.id ∩ R.comp R.inv = (fun x => (x, x)) '' R.dom) ∧
    (SetRel.id ∩ R.inv.comp R = (fun y => (y, y)) '' R.cod) ∧
    (SetRel.id ⊆ R.comp R.inv ↔ R.dom = Set.univ) ∧
    (SetRel.id ⊆ R.inv.comp R ↔ R.cod = Set.univ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, SetRel.mem_id, SetRel.mem_comp, SetRel.mem_inv,
      Set.mem_image, SetRel.mem_dom, Prod.mk.injEq]
    aesop
  · ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, SetRel.mem_id, SetRel.mem_comp, SetRel.mem_inv,
      Set.mem_image, SetRel.mem_cod, Prod.mk.injEq]
    aesop
  · constructor
    · intro h
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨y, hy, _⟩ := h (show (x, x) ∈ SetRel.id from rfl)
      exact ⟨y, hy⟩
    · intro h
      rintro ⟨x, y⟩ rfl
      have hx : x ∈ R.dom := by rw [h]; trivial
      obtain ⟨b, hb⟩ := hx
      exact ⟨b, hb, hb⟩
  · constructor
    · intro h
      apply Set.eq_univ_of_forall
      intro y
      obtain ⟨x, hx, _⟩ := h (show (y, y) ∈ SetRel.id from rfl)
      exact ⟨x, hx⟩
    · intro h
      rintro ⟨x, y⟩ rfl
      have hx : x ∈ R.cod := by rw [h]; trivial
      obtain ⟨a, ha⟩ := hx
      exact ⟨a, ha, ha⟩
abbrev IdentityAndConverseProductsQuery := @prose_candidate_P049L024

theorem prose_candidate_P049L025 (R : SetRel α α) : R.IsRefl ↔ SetRel.id ⊆ R := SetRel.id_subset_iff.symm
abbrev ReflexiveIffContainsIdentity := @prose_candidate_P049L025

theorem theorem_P049L025O02 (R : SetRel α α) : R.IsSymm ↔ R ⊆ R.inv := by
  constructor
  · intro h p hp; exact h.symm p.1 p.2 hp
  · intro h; exact ⟨fun _ _ hp => h hp⟩
abbrev SymmetricIffIncludedInConverse := @theorem_P049L025O02

theorem theorem_P049L025O03 (R : SetRel α α) : R.IsTrans ↔ R.comp R ⊆ R := SetRel.isTrans_iff_comp_subset_self
abbrev TransitiveIffCompositeIncluded := @theorem_P049L025O03

end Halmos.NaiveSetTheory.Section10
