import Mathlib.Data.Set.Lattice.Image
import Mathlib.Logic.Equiv.Set

/-! Direct images, inverse images, and inverses on a range. -/
namespace Halmos.NaiveSetTheory.Section10

universe u v w
variable {α : Type u} {β : Type v} {ι : Type w}

abbrev definition_P046L004 := @Set.image α β
abbrev DirectImageOperator := @definition_P046L004

theorem theorem_P046L008 (f : α → β) (A : ι → Set α) : f '' (⋃ i, A i) = ⋃ i, f '' A i :=
  Set.image_iUnion
abbrev DirectImagePreservesFamilyUnions := @theorem_P046L008

theorem exercise_P046L009 : ∃ (f : Fin 2 → Fin 1) (A B : Set (Fin 2)),
    f '' (A ∩ B) ≠ (f '' A) ∩ (f '' B) := by
  refine ⟨fun _ => 0, {0}, {1}, ?_⟩
  intro h
  have hm : (0 : Fin 1) ∈ ((fun _ : Fin 2 => (0 : Fin 1)) '' ({0} : Set (Fin 2))) ∩
      ((fun _ : Fin 2 => (0 : Fin 1)) '' ({1} : Set (Fin 2))) := by simp
  rw [← h] at hm
  obtain ⟨x, hx, _⟩ := hm
  have hx0 : x = 0 := hx.1
  have hx1 : x = 1 := hx.2
  exact (by decide : (0 : Fin 2) ≠ 1) (hx0.symm.trans hx1)
abbrev DirectImageNeedNotPreserveIntersections := @exercise_P046L009

theorem exercise_P046L009O02 : ∃ (f : Fin 2 → Fin 1) (A : Set (Fin 2)), f '' Aᶜ ≠ (f '' A)ᶜ := by
  refine ⟨fun _ => 0, {0}, ?_⟩
  intro h
  have hm : (0 : Fin 1) ∈ (fun _ : Fin 2 => (0 : Fin 1)) '' ({0} : Set (Fin 2))ᶜ :=
    ⟨1, by decide, rfl⟩
  rw [h] at hm
  exact hm ⟨0, rfl, rfl⟩
abbrev DirectImageNeedNotPreserveComplements := @exercise_P046L009O02

abbrev definition_P046L014 := @Set.preimage α β
abbrev InverseImage := @definition_P046L014

abbrev definition_P046L015 := @Set.preimage α β
abbrev InverseImageOperator := @definition_P046L015

theorem theorem_P046L019 (f : α → β) : Function.Surjective f ↔
    ∀ B : Set β, B.Nonempty → (f ⁻¹' B).Nonempty := by
  constructor
  · intro h B ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := h y
    exact ⟨x, hy⟩
  · intro h y
    obtain ⟨x, hx⟩ := h {y} (Set.singleton_nonempty y)
    exact ⟨x, hx⟩
abbrev OntoIffNonemptyInverseImages := @theorem_P046L019

theorem theorem_P046L022 (f : α → β) : Function.Injective f ↔
    ∀ y ∈ Set.range f, ∃ x, f ⁻¹' {y} = {x} := by
  constructor
  · rintro hf y ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    ext z
    exact ⟨fun h => hf h, fun h => congrArg f h⟩
  · intro h x z hxz
    obtain ⟨a, ha⟩ := h (f x) ⟨x, rfl⟩
    have hx : x ∈ ({a} : Set α) := ha ▸ (show x ∈ f ⁻¹' {f x} from rfl)
    have hz : z ∈ ({a} : Set α) := ha ▸ (show z ∈ f ⁻¹' {f x} from hxz.symm)
    exact hx.trans hz.symm
abbrev OneToOneIffSingletonFibers := @theorem_P046L022

noncomputable abbrev definition_P046L024 (f : α → β) (hf : Function.Injective f) :=
  (Equiv.ofInjective f hf).symm
noncomputable abbrev InverseFunctionOnRange := @definition_P046L024

theorem prose_candidate_P046L027 (f : α → β) (hf : Function.Injective f) (x : α) (y : Set.range f) :
    InverseFunctionOnRange f hf y = x ↔ f x = y.val := by
  constructor
  · intro h; rw [← h]; exact Equiv.apply_ofInjective_symm hf y
  · intro h
    apply hf
    exact (Equiv.apply_ofInjective_symm hf y).trans h.symm
abbrev InverseFunctionValueIff := @prose_candidate_P046L027

theorem theorem_P047L013 (f : α → β) (B : Set β) : f '' (f ⁻¹' B) ⊆ B := Set.image_preimage_subset f B
abbrev ImageOfInverseImageSubset := @theorem_P047L013

theorem theorem_P047L017 (f : α → β) (hf : Function.Surjective f) (B : Set β) : f '' (f ⁻¹' B) = B :=
  Set.image_preimage_eq B hf
abbrev OntoImageOfInverseImage := @theorem_P047L017

theorem theorem_P047L022 (f : α → β) (A : Set α) : A ⊆ f ⁻¹' (f '' A) := Set.subset_preimage_image f A
abbrev SubsetInverseImageOfImage := @theorem_P047L022

theorem theorem_P047L025 (f : α → β) (hf : Function.Injective f) (A : Set α) : f ⁻¹' (f '' A) = A :=
  Set.preimage_image_eq A hf
abbrev InjectiveInverseImageOfImage := @theorem_P047L025

theorem theorem_P047L032 (f : α → β) (B : ι → Set β) : f ⁻¹' (⋃ i, B i) = ⋃ i, f ⁻¹' B i :=
  Set.preimage_iUnion
abbrev InverseImagePreservesFamilyUnions := @theorem_P047L032

theorem theorem_P047L034 (f : α → β) (B : ι → Set β) : f ⁻¹' (⋂ i, B i) = ⋂ i, f ⁻¹' B i :=
  Set.preimage_iInter
abbrev InverseImagePreservesFamilyIntersections := @theorem_P047L034

theorem theorem_P047L039 (f : α → β) (B : Set β) : f ⁻¹' Bᶜ = (f ⁻¹' B)ᶜ := Set.preimage_compl
abbrev InverseImageComplement := @theorem_P047L039

end Halmos.NaiveSetTheory.Section10
