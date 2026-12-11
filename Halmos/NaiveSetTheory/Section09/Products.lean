import Halmos.NaiveSetTheory.Section09.Families
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Restrict
import Mathlib.Logic.Equiv.Prod

/-! Indexed products and their restriction projections. -/
namespace Halmos.NaiveSetTheory.Section09

universe u v w z
variable {α : Type u} {ι : Type v} {κ : Type w} {β : Type z}

theorem theorem_P044L012 (a b : ι) (hab : a ≠ b) (hcover : ∀ i, i = a ∨ i = b)
    (X Y : Set α) : Function.Bijective
      (fun f : {f : ι → α // f a ∈ X ∧ f b ∈ Y} =>
        (⟨f.val a, f.property.1⟩, ⟨f.val b, f.property.2⟩) :
          {f : ι → α // f a ∈ X ∧ f b ∈ Y} → X × Y) := by
  classical
  constructor
  · intro f g h
    apply Subtype.ext
    funext i
    rcases hcover i with rfl | rfl
    · exact congrArg (fun p : X × Y => p.1.val) h
    · exact congrArg (fun p : X × Y => p.2.val) h
  · rintro ⟨x, y⟩
    refine ⟨⟨fun i => if i = a then x.val else y.val, ?_⟩, ?_⟩
    · simp [hab.symm, x.property, y.property]
    · apply Prod.ext <;> apply Subtype.ext <;> simp [hab.symm]
abbrev PairIndexedFamiliesCorrespondToPairs := @theorem_P044L012

abbrev definition_P044L019 (X : ι → Set α) := Set.pi Set.univ X
abbrev FamilyProduct := @definition_P044L019

theorem FamilyProductBridge (X : ι → Set α) : Nonempty ((FamilyProduct X) ≃ (∀ i, X i)) := by
  refine ⟨{
    toFun := fun f i => ⟨f.val i, f.property i (Set.mem_univ i)⟩
    invFun := fun f => ⟨fun i => (f i).val, fun i _ => (f i).property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }⟩

theorem theorem_P044L027 (X : Set α) :
    Nonempty ((FamilyProduct (fun _ : ι => X)) ≃ (ι → X)) := FamilyProductBridge _
abbrev ConstantFamilyProduct := @theorem_P044L027

theorem theorem_P044L028 (X : Fin 2 → Type u) : Nonempty ((∀ i, X i) ≃ X 0 × X 1) :=
  ⟨piFinTwoEquiv X⟩
abbrev TwoIndexedProductCorrespondence := @theorem_P044L028

theorem theorem_P044L030 [Unique ι] (X : ι → Type u) : Nonempty ((∀ i, X i) ≃ X default) :=
  ⟨Equiv.piUnique X⟩
abbrev SingletonIndexedProductCorrespondence := @theorem_P044L030

abbrev prose_candidate_P044L031 (n : ℕ) := Fin n → α
abbrev FiniteIndexedTuple := @prose_candidate_P044L031

abbrev definition_P044L033 (X : ι → Type u) (J : Set ι) := J.restrict (π := X)
abbrev PartialProductProjection := @definition_P044L033

theorem prose_candidate_P044L040 (X : ι → Type u) (J : Set ι) :
    (Function.Surjective (PartialProductProjection X J) ↔
      IsEmpty (∀ j : J, X j) ∨ Nonempty (∀ j : {i // i ∉ J}, X j)) ∧
    (Nonempty (∀ i, X i) → Function.Surjective (PartialProductProjection X J)) := by
  classical
  have hc : Function.Surjective (PartialProductProjection X J) ↔
      IsEmpty (∀ j : J, X j) ∨ Nonempty (∀ j : {i // i ∉ J}, X j) := by
    constructor
    · intro h
      by_cases hn : Nonempty (∀ j : J, X j)
      · obtain ⟨g⟩ := hn
        obtain ⟨f, _⟩ := h g
        exact Or.inr ⟨fun j => f j⟩
      · exact Or.inl ⟨fun g => hn ⟨g⟩⟩
    · intro h g
      rcases h with he | hn
      · exact (he.false g).elim
      · obtain ⟨k⟩ := hn
        let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ J) X
        exact ⟨e.symm (g, k), congrArg Prod.fst (e.apply_symm_apply (g, k))⟩
  refine ⟨hc, ?_⟩
  rintro ⟨f⟩
  exact hc.mpr (Or.inr ⟨fun j => f j⟩)
abbrev PartialProductProjectionOntoCriterion := @prose_candidate_P044L040

abbrev prose_candidate_P044L041 (X : ι → Type u) (j : ι) (f : ∀ i, X i) := f j
abbrev FamilyCoordinateProjection := @prose_candidate_P044L041

abbrev prose_candidate_P045L007 (X : ι → Type u) := (∀ i, X i) → β
abbrev FunctionOfSeveralVariables := @prose_candidate_P045L007

theorem exercise_P045L009 (A : ι → Set α) (B : κ → Set β) :
    (⋃ i, A i) ×ˢ (⋃ j, B j) = ⋃ p : ι × κ, A p.1 ×ˢ B p.2 := by
  ext x
  simp only [Set.mem_prod, Set.mem_iUnion]
  exact ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => ⟨(i, j), hi, hj⟩,
    fun ⟨⟨i, j⟩, hi, hj⟩ => ⟨⟨i, hi⟩, ⟨j, hj⟩⟩⟩
abbrev ProductOfFamilyUnions := @exercise_P045L009

theorem exercise_P045L010 [Nonempty ι] [Nonempty κ] (A : ι → Set α) (B : κ → Set β) :
    (⋂ i, A i) ×ˢ (⋂ j, B j) = ⋂ p : ι × κ, A p.1 ×ˢ B p.2 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  ext x
  simp only [Set.mem_prod, Set.mem_iInter]
  exact ⟨fun h p => ⟨h.1 p.1, h.2 p.2⟩,
    fun h => ⟨fun i => (h (i, j₀)).1, fun j => (h (i₀, j)).2⟩⟩
abbrev ProductOfFamilyIntersections := @exercise_P045L010

theorem exercise_P045L013 [Nonempty ι] (A : ι → Set α) (i : ι) : (⋂ j, A j) ⊆ A i := Set.iInter_subset A i
abbrev FamilyIntersectionLowerBound := @exercise_P045L013

theorem exercise_P045L013O02 (A : ι → Set α) (i : ι) : A i ⊆ ⋃ j, A j := Set.subset_iUnion A i
abbrev FamilyUnionUpperBound := @exercise_P045L013O02

theorem prose_candidate_P045L014 (A : ι → Set α) (U : Set α) :
    U = ⋃ i, A i ↔ (∀ i, A i ⊆ U) ∧ ∀ V, (∀ i, A i ⊆ V) → U ⊆ V := by
  constructor
  · rintro rfl; exact ⟨Set.subset_iUnion A, fun _ h => Set.iUnion_subset h⟩
  · rintro ⟨h, hleast⟩
    exact (hleast _ (Set.subset_iUnion A)).antisymm (Set.iUnion_subset h)
abbrev FamilyUnionLeastUpperBound := @prose_candidate_P045L014

theorem exercise_P045L016 [Nonempty ι] (A : ι → Set α) (L : Set α) :
    L = ⋂ i, A i ↔ (∀ i, L ⊆ A i) ∧ ∀ M, (∀ i, M ⊆ A i) → M ⊆ L := by
  constructor
  · rintro rfl; exact ⟨Set.iInter_subset A, fun _ h => Set.subset_iInter h⟩
  · rintro ⟨h, hgreatest⟩
    exact (Set.subset_iInter h).antisymm (hgreatest _ (Set.iInter_subset A))
abbrev FamilyIntersectionGreatestLowerBound := @exercise_P045L016

end Halmos.NaiveSetTheory.Section09
