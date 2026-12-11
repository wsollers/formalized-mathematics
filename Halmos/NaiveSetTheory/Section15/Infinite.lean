import Halmos.NaiveSetTheory.Section15.Choice

/-! Recursive selections and proper self-embeddings of infinite sets. -/
namespace Halmos.NaiveSetTheory.Section15
universe u
variable {α : Type u}

theorem theorem_P068L037 (X : Set α) (hX : X.Infinite) :
    ∃ E : Set α, E ⊆ X ∧ Nonempty (ℕ ≃ E) := by
  let g : ℕ → α := fun n => (hX.natEmbedding X n).val
  have hg : Function.Injective g := Subtype.val_injective.comp (hX.natEmbedding X).injective
  exact ⟨Set.range g, by rintro _ ⟨n,rfl⟩; exact (hX.natEmbedding X n).property,
    ⟨Equiv.ofInjective g hg⟩⟩
abbrev InfiniteHasOmegaSubset := @theorem_P068L037
abbrev definition_P069L015 (X : Set α) := {A : Set α // A ⊆ X ∧ A.Finite}
abbrev FiniteSubsets := @definition_P069L015
theorem prose_candidate_P069L016 (X A : Set α) (hX : X.Infinite) (hA : A.Finite) :
    (X \ A).Nonempty := (hX.sdiff hA).nonempty
abbrev InfiniteMinusFiniteNonempty := @prose_candidate_P069L016

def prose_candidate_P069L018 (X : Set α) (hX : X.Infinite)
    (f : {A : Set α // A ⊆ X ∧ A.Nonempty} → α) (hf : ChoiceFunction X f)
    (A : FiniteSubsets X) : FiniteSubsets X :=
  let B : {A : Set α // A ⊆ X ∧ A.Nonempty} :=
    ⟨X \ A.val, Set.sdiff_subset, (hX.sdiff A.property.2).nonempty⟩
  ⟨insert (f B) A.val, Set.insert_subset (hf B).1 A.property.1, A.property.2.insert _⟩
abbrev ChoiceAdjoinMap := @prose_candidate_P069L018
abbrev FiniteChoiceSequence (X : Set α) (hX : X.Infinite)
    (f : {A : Set α // A ⊆ X ∧ A.Nonempty} → α) (hf : ChoiceFunction X f) (n : ℕ) :=
  (ChoiceAdjoinMap X hX f hf)^[n] ⟨∅,Set.empty_subset X,Set.finite_empty⟩
theorem theorem_P069L019 (X : Set α) (hX : X.Infinite)
    (f : {A : Set α // A ⊆ X ∧ A.Nonempty} → α) (hf : ChoiceFunction X f) :
    ∃ U : ℕ → FiniteSubsets X, U 0 = ⟨∅,Set.empty_subset X,Set.finite_empty⟩ ∧
      ∀ n, U (n+1) = ChoiceAdjoinMap X hX f hf (U n) :=
  ⟨FiniteChoiceSequence X hX f hf,rfl,fun n => Function.iterate_succ_apply' _ n _⟩
abbrev RecursiveFiniteChoiceSequence := @theorem_P069L019
abbrev definition_P069L020 (X : Set α) (hX : X.Infinite)
    (f : {A : Set α // A ⊆ X ∧ A.Nonempty} → α) (hf : ChoiceFunction X f) (n : ℕ) :=
  f ⟨X \ (FiniteChoiceSequence X hX f hf n).val, Set.sdiff_subset,
    (hX.sdiff (FiniteChoiceSequence X hX f hf n).property.2).nonempty⟩
abbrev RecursiveSelectedSequence := @definition_P069L020
theorem RecursiveSelectedInCarrier (X : Set α) (hX : X.Infinite)
    (f : {A : Set α // A ⊆ X ∧ A.Nonempty} → α) (hf : ChoiceFunction X f) (n : ℕ) :
    RecursiveSelectedSequence X hX f hf n ∈ X :=
  (hf ⟨X \ (FiniteChoiceSequence X hX f hf n).val, Set.sdiff_subset,
    (hX.sdiff (FiniteChoiceSequence X hX f hf n).property.2).nonempty⟩).1
theorem theorem_P069L023 (X : Set α) (hX : X.Infinite)
    (f : {A : Set α // A ⊆ X ∧ A.Nonempty} → α) (hf : ChoiceFunction X f) (n : ℕ) :
    RecursiveSelectedSequence X hX f hf n ∉ (FiniteChoiceSequence X hX f hf n).val :=
  (hf ⟨X \ (FiniteChoiceSequence X hX f hf n).val, Set.sdiff_subset,
    (hX.sdiff (FiniteChoiceSequence X hX f hf n).property.2).nonempty⟩).2
abbrev SelectedValueOutsideCurrentSet := @theorem_P069L023
theorem theorem_P069L023O02 (X : Set α) (hX : X.Infinite)
    (f : {A : Set α // A ⊆ X ∧ A.Nonempty} → α) (hf : ChoiceFunction X f) (n : ℕ) :
    RecursiveSelectedSequence X hX f hf n ∈ (FiniteChoiceSequence X hX f hf (n+1)).val := by
  unfold FiniteChoiceSequence
  rw [Function.iterate_succ_apply']
  exact Set.mem_insert _ _
abbrev SelectedValueInNextSet := @theorem_P069L023O02
theorem theorem_P069L024 (X : Set α) (hX : X.Infinite)
    (f : {A : Set α // A ⊆ X ∧ A.Nonempty} → α) (hf : ChoiceFunction X f) :
    Monotone (fun n => (FiniteChoiceSequence X hX f hf n).val) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold FiniteChoiceSequence
  rw [Function.iterate_succ_apply']
  exact Set.subset_insert _ _
abbrev RecursiveFiniteSetsMonotone := @theorem_P069L024
theorem theorem_P069L025 (X : Set α) (hX : X.Infinite)
    (f : {A : Set α // A ⊆ X ∧ A.Nonempty} → α) (hf : ChoiceFunction X f) :
    Function.Injective (RecursiveSelectedSequence X hX f hf) := by
  have hne {n m : ℕ} (h : n < m) : RecursiveSelectedSequence X hX f hf n ≠ RecursiveSelectedSequence X hX f hf m := by
    intro he
    have hm := theorem_P069L024 X hX f hf (Nat.succ_le_of_lt h) (theorem_P069L023O02 X hX f hf n)
    exact theorem_P069L023 X hX f hf m (he ▸ hm)
  intro n m he
  rcases lt_trichotomy n m with hn | heq | hm
  · exact (hne hn he).elim
  · exact heq
  · exact (hne hm he.symm).elim
abbrev RecursiveSelectedSequenceInjective := @theorem_P069L025

noncomputable abbrev definition_P069L035 (v : ℕ ↪ α) : α → α :=
  Function.extend v (fun n => v (n+1)) id
noncomputable abbrev ShiftAlongOmegaEmbedding := @definition_P069L035
theorem ShiftAlongOmegaBridge (v : ℕ ↪ α) :
    (∀ n, ShiftAlongOmegaEmbedding v (v n) = v (n+1)) ∧
      (∀ x, x ∉ Set.range v → ShiftAlongOmegaEmbedding v x = x) :=
  ⟨fun n => v.injective.extend_apply _ _ n, fun x hx => Function.extend_apply' _ _ x hx⟩
theorem theorem_P069L037 (v : ℕ ↪ α) :
    Function.Injective (ShiftAlongOmegaEmbedding v) ∧
      Set.range (ShiftAlongOmegaEmbedding v) = Set.univ \ {v 0} ∧
      Set.range (ShiftAlongOmegaEmbedding v) ⊂ Set.univ := by
  classical
  obtain ⟨hin,hout⟩ := ShiftAlongOmegaBridge v
  have hi : Function.Injective (ShiftAlongOmegaEmbedding v) := by
    intro x y he
    by_cases hx : x ∈ Set.range v <;> by_cases hy : y ∈ Set.range v
    · obtain ⟨n,rfl⟩ := hx
      obtain ⟨m,rfl⟩ := hy
      rw [hin,hin] at he
      have := v.injective he
      have : n = m := by omega
      exact congrArg v this
    · obtain ⟨n,rfl⟩ := hx
      rw [hin,hout y hy] at he
      exact (hy ⟨n+1,he⟩).elim
    · obtain ⟨m,rfl⟩ := hy
      rw [hout x hx,hin] at he
      exact (hx ⟨m+1,he.symm⟩).elim
    · simpa only [hout x hx,hout y hy] using he
  have hr : Set.range (ShiftAlongOmegaEmbedding v) = Set.univ \ {v 0} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨Set.mem_univ _, ?_⟩
      by_cases hy : y ∈ Set.range v
      · obtain ⟨n,rfl⟩ := hy
        rw [hin]
        intro he
        have := v.injective (Set.mem_singleton_iff.mp he)
        omega
      · rw [hout y hy]
        intro he
        exact hy ⟨0,(Set.mem_singleton_iff.mp he).symm⟩
    · rintro ⟨_,hx⟩
      by_cases hxv : x ∈ Set.range v
      · obtain ⟨n,rfl⟩ := hxv
        have hn : n ≠ 0 := by rintro rfl; exact hx (Set.mem_singleton _)
        obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        exact ⟨v m,hin m⟩
      · exact ⟨x,hout x hxv⟩
  refine ⟨hi,hr,Set.ssubset_univ_iff.mpr ?_⟩
  intro he
  have : v 0 ∈ Set.range (ShiftAlongOmegaEmbedding v) := he.symm ▸ Set.mem_univ _
  simp [hr] at this
abbrev ShiftEmbeddingIsProperSelfInjection := @theorem_P069L037

theorem prose_candidate_P069L031 (X : Set α) :
    X.Infinite ↔ ∃ E : Set α, E ⊂ X ∧ Nonempty (X ≃ E) := by
  constructor
  · intro hX
    let v := hX.natEmbedding X
    obtain ⟨hi,hr,hproper⟩ := theorem_P069L037 v
    let g : X → α := fun x => (ShiftAlongOmegaEmbedding v x).val
    have hgi : Function.Injective g := Subtype.val_injective.comp hi
    refine ⟨Set.range g,?_,⟨Equiv.ofInjective g hgi⟩⟩
    apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨by rintro _ ⟨x,rfl⟩; exact (ShiftAlongOmegaEmbedding v x).property, ?_⟩
    intro he
    have hm : (v 0).val ∈ Set.range g := he.symm ▸ (v 0).property
    obtain ⟨x,hx⟩ := hm
    have hx' : ShiftAlongOmegaEmbedding v x = v 0 := Subtype.ext hx
    have : v 0 ∈ Set.range (ShiftAlongOmegaEmbedding v) := ⟨x,hx'⟩
    simp [hr] at this
  · rintro ⟨E,hE,he⟩ hfin
    exact Section13.FiniteNotEquinumerousProperSubset X E hfin hE he
abbrev InfiniteIffEquinumerousProperSubset := @prose_candidate_P069L031
abbrev prose_candidate_P069L039 (X : Set α) := X.Infinite
abbrev DedekindInfinityConvention := @prose_candidate_P069L039

end Halmos.NaiveSetTheory.Section15
